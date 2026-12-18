import HenselFinite
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open Polynomial IsLocalRing
noncomputable section

namespace D2

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]

/-- In a local integral domain containing all roots of a monic polynomial, a simple root modulo the maximal ideal lifts. -/
theorem lift_in_local_split {f : A[X]} (hm : f.Monic) (hs : f.Splits)
    (a : A) (ha : f.eval a ∈ maximalIdeal A) (hd : IsUnit (f.derivative.eval a)) :
    ∃ b : A, f.eval b = 0 ∧ b - a ∈ maximalIdeal A ∧ IsUnit (f.derivative.eval b) := by
  classical
  have hb : ∃ b ∈ f.roots, ¬ IsUnit (a - b) := by
    by_contra! hf
    apply ((mem_maximalIdeal (f.eval a)).mp ha)
    rw [hs.eval_eq_prod_roots_of_monic hm, IsUnit.multisetProd_iff]
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hc
    exact hf b hb
  obtain ⟨b, hbr, hnon⟩ := hb
  have hΔ : b - a ∈ maximalIdeal A := by
    rw [← neg_sub]
    exact (maximalIdeal A).neg_mem ((mem_maximalIdeal (a - b)).mpr hnon)
  have hr : residue A b = residue A a := by
    apply sub_eq_zero.mp
    rw [← map_sub, residue_eq_zero_iff]
    exact hΔ
  refine ⟨b, (mem_roots hm.ne_zero).mp hbr, hΔ, ?_⟩
  apply (residue_ne_zero_iff_isUnit _).1
  rw [← eval_map_apply, hr, eval_map_apply]
  exact (residue_ne_zero_iff_isUnit _).2 hd

end D2
