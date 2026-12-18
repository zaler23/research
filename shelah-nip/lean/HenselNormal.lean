import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

open Polynomial
noncomputable section

namespace D2

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Normal K E]

/-- In a normal extension, a separable element fixed by all automorphisms lies in the base field.
    An annihilating polynomial with nonzero derivative witnesses separability without assuming the whole extension is separable. -/
theorem mem_base_of_fixed_simple_root (p : K[X]) (x : E) (hx : aeval x p = 0)
    (hd : aeval x p.derivative ≠ 0) (hfixed : ∀ σ : E ≃ₐ[K] E, σ x = x) :
    x ∈ (algebraMap K E).range := by
  classical
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let m := minpoly K x
  have hmdiv : m ∣ p := minpoly.dvd K x hx
  have hsep : m.Separable := by
    apply (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2
    intro hz
    obtain ⟨r, rfl⟩ := hmdiv
    apply hd
    rw [derivative_mul, map_add, map_mul, map_mul, hz, map_zero, zero_mul]
    have hx' : aeval x m = 0 := minpoly.aeval K x
    simp [hx']
  have hsplit : (m.map (algebraMap K E)).Splits := Normal.splits inferInstance x
  have hroots (y : m.rootSet E) : (y : E) = x := by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hi.isAlgebraic (aeval_eq_zero_of_mem_rootSet y.2)
    exact hσ.symm.trans (hfixed σ)
  have hcard : Fintype.card (m.rootSet E) ≤ 1 := Fintype.card_le_one_iff.mpr
    (fun y z => Subtype.ext ((hroots y).trans (hroots z).symm))
  rw [card_rootSet_eq_natDegree hsep hsplit] at hcard
  exact minpoly.natDegree_eq_one_iff.mp (Nat.le_antisymm hcard (minpoly.natDegree_pos hi))

end D2
