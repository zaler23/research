import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic

/-! In characteristic p, a cyclic extension of degree p forces an
Artin–Schreier equation with no solution in its base. -/

open scoped Classical
open IntermediateField Submodule
noncomputable section

namespace D2

universe u

variable {K E : Type u} [Field K] [Field E] [Algebra K E]

theorem entrance_mem_fixedField_zpowers_iff [FiniteDimensional K E]
    (σ : Gal(E/K)) (x : E) :
    x ∈ fixedField (Subgroup.zpowers σ) ↔ σ x = x := by
  rw [mem_fixedField_iff]
  refine ⟨fun h => h σ (Subgroup.mem_zpowers σ), ?_⟩
  intro h τ hτ
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr hτ
  have hp (j : ℕ) : (σ ^ j) x = x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ]
      change (σ ^ j) (σ x) = x
      rw [h, ih]
  exact hj ▸ hp j

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- If Artin–Schreier is surjective in all finite extensions, the degree of
any finite Galois extension is prime to the characteristic. -/
theorem entrance_not_dvd_galois
    (hasAS : ∀ (M : Type u) [Field M] [Algebra K M] [FiniteDimensional K M],
      ∀ a : M, ∃ z : M, z ^ p - z = a)
    [FiniteDimensional K E] [IsGalois K E] :
    ¬ p ∣ Module.finrank K E := by
  intro hp
  have hcard := (IsGalois.card_aut_eq_finrank K E).symm ▸ hp
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := Gal(E/K)) p hcard
  let H := Subgroup.zpowers σ
  let M := fixedField H
  let τ : Gal(E/M) := subgroupEquivAlgEquiv H ⟨σ, Subgroup.mem_zpowers σ⟩
  let : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  have hM : Module.finrank M E = p := by
    rw [show M = fixedField H from rfl, finrank_fixedField_eq_card, Nat.card_zpowers, hσ]
  have hτ (x : E) : τ x = x ↔ x ∈ M :=
    (entrance_mem_fixedField_zpowers_iff σ x).symm
  let f : E →ₗ[M] E := τ.toLinearMap - LinearMap.id
  let T := Algebra.trace M E
  have hf (x : E) : f x = τ x - x := rfl
  have hker : f.ker = (Algebra.linearMap M E).range := by
    ext x
    rw [LinearMap.mem_ker, hf, sub_eq_zero, hτ, LinearMap.mem_range]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  have hkrank : Module.finrank M f.ker = 1 := by
    rw [hker, LinearMap.finrank_range_of_inj (algebraMap M E).injective,
      Module.finrank_self]
  have hrange : f.range ≤ T.ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, hf, map_sub, Algebra.trace_eq_of_algEquiv τ, sub_self]
  have hTrank : Module.finrank M T.range = 1 := by
    rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective M E), finrank_top,
      Module.finrank_self]
  have hd₁ := f.finrank_range_add_finrank_ker
  have hd₂ := T.finrank_range_add_finrank_ker
  have heq : f.range = T.ker := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  have h1 : (1 : E) ∈ f.range := by
    rw [heq, LinearMap.mem_ker]
    change Algebra.trace M E (algebraMap M E 1) = 0
    rw [Algebra.trace_algebraMap, hM, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  obtain ⟨x, hx⟩ := h1
  have hτx : τ x = x + 1 := (sub_eq_iff_eq_add.mp (hf x ▸ hx)).trans (add_comm _ _)
  have ha : x ^ p - x ∈ M := by
    rw [← hτ, map_sub, map_pow, hτx, add_pow_char, one_pow]
    ring
  obtain ⟨z, hz⟩ := hasAS M (⟨x ^ p - x, ha⟩ : M)
  have hz' : (z : E) ^ p - (z : E) = x ^ p - x := by
    exact congrArg (fun a : M => (a : E)) hz
  have hxz : (x - (z : E)) ^ p = x - z := by
    rw [sub_pow_char]
    linear_combination -hz'
  have hprime : x - (z : E) ∈ (⊥ : Subfield E) :=
    (Subfield.mem_bot_iff_pow_eq_self E p).mpr hxz
  obtain ⟨j, hj⟩ := (mem_bot_iff_intCast p E).mp hprime
  have hfix : τ (x - (z : E)) = x - z := by
    rw [← hj, map_intCast]
  rw [map_sub, hτx, (hτ _).mpr z.property] at hfix
  have hzero : (1 : E) = 0 := by linear_combination hfix
  exact one_ne_zero hzero

end D2
