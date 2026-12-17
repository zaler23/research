import Constants
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Artin–Schreier surjectivity supplies a tower from any finite subfield. -/

open scoped Classical
open Polynomial IntermediateField
noncomputable section

namespace D2

universe u

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem entrance_next_constant
    (has : ∀ a : K, ∃ x : K, x ^ p - x = a)
    (C : Subfield K) [Fintype C] {m : ℕ} (hc : Fintype.card C = p ^ m) :
    ∃ (D : Subfield K) (_ : Fintype D), Fintype.card D = p ^ (m * p) := by
  let f : C → C := fun x => x ^ p - x
  have hns : ¬ Function.Surjective f := by
    intro h
    have hinj := (Finite.injective_iff_surjective (f := f)).mpr h
    exact zero_ne_one (hinj (by simp [f, (Fact.out : p.Prime).ne_zero]))
  simp only [Function.Surjective, not_forall] at hns
  obtain ⟨c, hnc⟩ := hns
  obtain ⟨x, hx⟩ := has (c : K)
  have hxC : x ∉ C := by
    intro hx'
    exact hnc ⟨⟨x, hx'⟩, Subtype.val_injective hx⟩
  let g : C[X] := X ^ p - X - Polynomial.C c
  have hgdeg : g.natDegree = p := by
    rw [show g = (X ^ p - X) - Polynomial.C c from rfl,
      natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
  have hgmonic : g.Monic := by
    unfold g
    have hpx : (1 : WithBot ℕ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h₁ : (X ^ p - X : C[X]).Monic :=
      (monic_X_pow p).sub_of_left (by simpa [degree_X_pow] using hpx)
    apply h₁.sub_of_left
    apply (degree_C_le).trans_lt
    rw [degree_eq_natDegree h₁.ne_zero, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
    exact lt_trans (by decide : (0 : WithBot ℕ) < 1) hpx
  have hgeval : aeval x g = 0 := by
    have h : x ^ p - x = algebraMap C K c := hx
    simpa [g, sub_eq_zero] using h
  have hxint : IsIntegral C x := ⟨g, hgmonic, hgeval⟩
  let E := C⟮x⟯
  let : FiniteDimensional C E := adjoin.finiteDimensional hxint
  let : Finite E := Module.finite_of_finite C
  let I : Fintype E := Fintype.ofFinite E
  let D := E.toSubfield
  let I' : Fintype D := I
  let : Fintype D := I'
  let d := Module.finrank C E
  have hdpos : 0 < d := Module.finrank_pos
  have hdle : d ≤ p := by
    change Module.finrank C C⟮x⟯ ≤ p
    rw [adjoin.finrank hxint, ← hgdeg]
    exact natDegree_le_of_dvd (minpoly.dvd C x hgeval) hgmonic.ne_zero
  have hcard : Fintype.card D = p ^ (m * d) := by
    change Fintype.card E = _
    rw [Module.card_eq_pow_finrank (K := C), hc, ← pow_mul]
  let φ := iterateFrobenius K p m
  let σ := frobenius K p
  let w := φ x - x
  have hφc : φ (c : K) = (c : K) := by
    change (c : K) ^ (p ^ m) = (c : K)
    rw [← hc]
    exact (sub_mem_iff_pow C _).mp c.property
  have hwne : w ≠ 0 := by
    intro hw
    apply hxC
    apply (sub_mem_iff_pow C x).mpr
    simpa only [hc, ← iterateFrobenius_def] using sub_eq_zero.mp hw
  have hcomm : σ (φ x) = φ (σ x) := by
    change (x ^ (p ^ m)) ^ p = (x ^ p) ^ (p ^ m)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hσw : σ w = w := by
    have hxx : σ x - x = (c : K) := hx
    have hφ : φ (σ x) - φ x = (c : K) := by rw [← map_sub, hxx, hφc]
    rw [show σ w = σ (φ x) - σ x from map_sub σ _ _, hcomm]
    dsimp only [w]
    linear_combination hφ - hxx
  have hφw : φ w = w := by
    rw [show φ w = σ^[m] w by exact congrFun (coe_iterateFrobenius K p m) w]
    exact Function.iterate_fixed hσw m
  have hiter (k : ℕ) : φ^[k] x = x + k • w := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Function.iterate_succ_apply', hk, map_add, map_nsmul, hφw, succ_nsmul]
      dsimp only [w]
      abel
  have hxd : x ^ Fintype.card D = x :=
    (sub_mem_iff_pow D x).mp (subset_adjoin _ _ (Set.mem_singleton x))
  rw [hcard] at hxd
  change iterateFrobenius K p (m * d) x = x at hxd
  rw [iterateFrobenius_mul_apply, hiter, nsmul_eq_mul] at hxd
  have hzero : (d : K) * w = 0 := by linear_combination hxd
  have hdvd : p ∣ d := (CharP.cast_eq_zero_iff K p d).mp
    ((mul_eq_zero.mp hzero).resolve_right hwne)
  have hdeq : d = p := le_antisymm hdle (Nat.le_of_dvd hdpos hdvd)
  exact ⟨D, I', by simpa only [hdeq] using hcard⟩

/-- Iterated Artin–Schreier closure grows any given finite constant field of
order p^m to each order p^(m*p^r). -/
theorem entrance_constant_sequence (has : ∀ a : K, ∃ x : K, x ^ p - x = a)
    {m : ℕ} {C : Subfield K} [Fintype C] (hc : Fintype.card C = p ^ m) :
    ∀ r : ℕ, ∃ (D : Subfield K) (_ : Fintype D), Fintype.card D = p ^ (m * p ^ r) := by
  intro r
  induction r with
  | zero => exact ⟨C, inferInstance, by simpa using hc⟩
  | succ r hr =>
    obtain ⟨D, ID, hD⟩ := hr
    let : Fintype D := ID
    simpa only [pow_succ, Nat.mul_assoc] using
      entrance_next_constant has D hD

/-- Artin–Schreier surjectivity supplies finite constant fields of unbounded
cardinality. -/
theorem entrance_largeConstants (K : Type u) [Field K] [CharP K p]
    (has : ∀ a : K, ∃ x : K, x ^ p - x = a) (N : ℕ) :
    ∃ (C : Subfield K) (_ : Fintype C), N ≤ Fintype.card C := by
  let C := (⊥ : Subfield K)
  let : Fintype C := Subfield.fintypeBot K p
  have hC : Fintype.card C = p ^ 1 := by simpa using Subfield.fintypeCard_bot K p
  obtain ⟨D, ID, hD⟩ := entrance_constant_sequence has hC N
  refine ⟨D, ID, ?_⟩
  rw [hD, one_mul]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact (Nat.lt_two_pow_self (n := N)).le.trans
    ((Nat.pow_le_pow_left hp N).trans
      ((Nat.lt_two_pow_self (n := p ^ N)).le.trans (Nat.pow_le_pow_left hp _)))

end D2
