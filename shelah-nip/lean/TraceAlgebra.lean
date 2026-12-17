import Kummer
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Algebra.ZMod

/-! Finite subfields and Artin–Schreier equations for the trace argument. -/

open scoped Classical BigOperators
open Submodule Polynomial
noncomputable section

namespace D2

variable {L : Type*} [Field L]

/-- In any overfield the roots of the cardinality Frobenius are exactly the subfield. -/
theorem sub_mem_iff_pow (C : Subfield L) [Fintype C] (u : L) :
    u ∈ C ↔ u ^ Fintype.card C = u := by
  have hforward : ∀ v : L, v ∈ C → v ^ Fintype.card C = v := fun v hv =>
    congrArg (fun x : C => (x : L)) (FiniteField.pow_card (⟨v, hv⟩ : C))
  refine ⟨hforward u, ?_⟩
  intro hu
  let f : Polynomial L := X ^ Fintype.card C - X
  let s : Finset L := Finset.univ.image (fun t : C => (t : L))
  have hcard : 1 < Fintype.card C := Fintype.one_lt_card
  have hf : f ≠ 0 := X_pow_sub_X_ne_zero hcard
  have hfdeg : f.natDegree = Fintype.card C := natDegree_X_pow_sub_X hcard
  have hs : s.card = Fintype.card C := by
    simp [s, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsub : s ⊆ f.roots.toFinset := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
    simpa only [f, eval_sub, eval_pow, eval_X, sub_eq_zero] using
      hforward v v.property
  have hle : f.roots.toFinset.card ≤ s.card := by
    rw [hs, ← hfdeg]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have hu' : u ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
    simpa only [f, eval_sub, eval_pow, eval_X, sub_eq_zero] using hu
  rw [← heq] at hu'
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu'
  exact v.property

namespace TraceAlgebra

variable {p : ℕ} [Fact p.Prime] [CharP L p]

/-- An Artin–Schreier root over a subfield of order p^m belongs to the subfield
of order p^(p*m). -/
theorem artinSchreierRoot_mem (C D : Subfield L) [Fintype C] [Fintype D]
    {m : ℕ} (hc : Fintype.card C = p ^ m) (hd : Fintype.card D = p ^ (p * m))
    {u c : L} (huc : u ^ p - u = c) (hC : c ∈ C) : u ∈ D := by
  let φ := iterateFrobenius L p m
  let σ := frobenius L p
  let t := φ u - u
  have hφc : φ c = c := by
    change c ^ (p ^ m) = c
    rw [← hc]
    exact (sub_mem_iff_pow C c).mp hC
  have hcomm : σ (φ u) = φ (σ u) := by
    change (u ^ (p ^ m)) ^ p = (u ^ p) ^ (p ^ m)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hσt : σ t = t := by
    have huu : σ u - u = c := huc
    have hφ : φ (σ u) - φ u = c := by rw [← map_sub, huu, hφc]
    rw [show σ t = σ (φ u) - σ u from map_sub σ _ _, hcomm]
    dsimp only [t]
    linear_combination hφ - huu
  have hφt : φ t = t := by
    rw [show φ t = σ^[m] t by exact congrFun (coe_iterateFrobenius L p m) t]
    exact Function.iterate_fixed hσt m
  have hiter (k : ℕ) : φ^[k] u = u + k • t := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Function.iterate_succ_apply', hk, map_add, map_nsmul, hφt, succ_nsmul]
      dsimp only [t]
      abel
  apply (sub_mem_iff_pow D u).mpr
  rw [hd, Nat.mul_comm]
  change iterateFrobenius L p (m * p) u = u
  rw [iterateFrobenius_mul_apply, hiter, nsmul_eq_mul, CharP.cast_eq_zero L p, zero_mul, add_zero]

section Trace

variable (E : Type*) [Field E] [Fintype E] [CharP E p] [Algebra (ZMod p) E]

/-- The Artin–Schreier image in a finite field is the kernel of the trace to the
prime field. -/
theorem trace_eq_zero_iff_exists_artinSchreier (a : E) :
    Algebra.trace (ZMod p) E a = 0 ↔ ∃ u : E, u ^ p - u = a := by
  let : Module.Finite (ZMod p) E := Module.Finite.of_finite
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E
  let f : E →ₗ[ZMod p] E := σ.toLinearMap - LinearMap.id
  let T := Algebra.trace (ZMod p) E
  have hf (u : E) : f u = u ^ p - u := by
    change σ u - u = _
    rw [show (σ : E → E) = fun x => x ^ Fintype.card (ZMod p) from
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod p) E, ZMod.card]
  have hrange : f.range ≤ T.ker := by
    rintro a ⟨u, rfl⟩
    change T (σ u - u) = 0
    rw [map_sub, Algebra.trace_eq_of_algEquiv σ, sub_self]
  have hkerEquiv : (↥f.ker) ≃ (↥(⊥ : Subfield E)) :=
    Equiv.subtypeEquivRight fun u => by
      rw [LinearMap.mem_ker, hf, sub_eq_zero, Subfield.mem_bot_iff_pow_eq_self E p]
  have hcard : Nat.card (↥f.ker) = p :=
    (Nat.card_congr hkerEquiv).trans (Subfield.natCard_bot E p)
  have hker : Module.finrank (ZMod p) (↥f.ker) = 1 := by
    apply Nat.pow_right_injective (show 2 ≤ p from (Fact.out : p.Prime).two_le)
    have hh := Module.natCard_eq_pow_finrank (K := ZMod p) (V := ↥f.ker)
    rw [Nat.card_zmod, hcard] at hh
    simpa only [pow_one] using hh.symm
  have hT : Module.finrank (ZMod p) (↥T.range) = 1 := by
    rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective (ZMod p) E), finrank_top,
      Module.finrank_self]
  have hd₁ := f.finrank_range_add_finrank_ker
  have hd₂ := T.finrank_range_add_finrank_ker
  have heq : f.range = T.ker := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  change a ∈ T.ker ↔ _
  rw [← heq, LinearMap.mem_range]
  simp only [hf]

end Trace
end TraceAlgebra
end D2
