import Base
import Mathlib.Tactic

open scoped Pointwise BigOperators Classical

noncomputable section

namespace D2

/-- Finite sampling of affine coefficients includes zero slope; images of two distinct points remain independent. -/
def affineEval {F : Type*} [Field F] (a : F × F) (x : F) : F :=
  a.1 + a.2 * x

private def evalOnePerm {F : Type*} [Field F] (x : F) : (F × F) ≃ (F × F) where
  toFun a := (affineEval a x, a.2)
  invFun b := (b.1 - b.2 * x, b.2)
  left_inv a := by ext <;> simp [affineEval]
  right_inv a := by ext <;> simp [affineEval]

private def evalTwoPerm {F : Type*} [Field F] {x y : F} (h : x ≠ y) :
    (F × F) ≃ (F × F) where
  toFun a := (affineEval a x, affineEval a y)
  invFun b :=
    let r := (b.2 - b.1) / (y - x)
    (b.1 - r * x, r)
  left_inv a := by
    have hd : y - x ≠ 0 := sub_ne_zero.mpr h.symm
    have hr : (affineEval a y - affineEval a x) / (y - x) = a.2 := by
      apply (div_eq_iff hd).mpr
      simp only [affineEval]
      ring
    ext
    · change affineEval a x - (affineEval a y - affineEval a x) / (y - x) * x = a.1
      rw [hr]
      simp [affineEval]
    · exact hr
  right_inv b := by
    have hd : y - x ≠ 0 := sub_ne_zero.mpr h.symm
    have hr : (b.2 - b.1) / (y - x) * (y - x) = b.2 - b.1 :=
      div_mul_cancel₀ _ hd
    ext
    · simp [affineEval]
    · change b.1 - (b.2 - b.1) / (y - x) * x + (b.2 - b.1) / (y - x) * y = b.2
      linear_combination hr

private def splitPairs (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun a := (fun i => (a i).1, fun i => (a i).2)
  invFun b := fun i => (b.1 i, b.2 i)
  left_inv a := by funext i; rfl
  right_inv a := rfl

variable {F : Type*} [Field F] [Fintype F]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Evaluating independently drawn affine maps at a fixed point yields a uniform sample. -/
theorem affine_expect_one (x : F) (f : (I → F) → ℚ) :
    (𝔼 a : I → F × F, f (fun i => affineEval (a i) x)) = 𝔼 z : I → F, f z := by
  let e := (Equiv.piCongrRight (fun _ : I => evalOnePerm x)).trans (splitPairs I F F)
  calc
    _ = 𝔼 p : (I → F) × (I → F), f p.1 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp

/-- Evaluating the same independently drawn affine maps at two distinct points yields two independent uniform samples. -/
theorem affine_expect_two {x y : F} (h : x ≠ y) (f g : (I → F) → ℚ) :
    (𝔼 a : I → F × F, f (fun i => affineEval (a i) x) * g (fun i => affineEval (a i) y)) =
      (𝔼 z : I → F, f z) * (𝔼 z : I → F, g z) := by
  let e := (Equiv.piCongrRight (fun _ : I => evalTwoPerm h)).trans (splitPairs I F F)
  calc
    _ = 𝔼 p : (I → F) × (I → F), f p.1 * g p.2 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_mul_expect]

theorem affine_single_expect (x : F) (f : F → ℚ) :
    (𝔼 a : F × F, f (affineEval a x)) = 𝔼 z : F, f z := by
  calc
    _ = 𝔼 p : F × F, f p.1 := Fintype.expect_equiv (evalOnePerm x) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp

theorem affine_pair_expect {x y : F} (h : x ≠ y) (f : F → F → ℚ) :
    (𝔼 a : F × F, f (affineEval a x) (affineEval a y)) = 𝔼 z : F, 𝔼 w : F, f z w := by
  calc
    _ = 𝔼 p : F × F, f p.1 p.2 := Fintype.expect_equiv (evalTwoPerm h) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]

omit [Field F] in
/-- Expectations over uniformly drawn finite tuples factor across coordinates. -/
theorem expect_pi_product (f : I → F → ℚ) :
    (𝔼 z : I → F, ∏ i : I, f i (z i)) = ∏ i : I, (𝔼 z : F, f i z) := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

end D2
