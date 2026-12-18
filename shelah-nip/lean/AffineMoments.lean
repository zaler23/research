import Base
import Mathlib.Tactic

open scoped BigOperators Classical

noncomputable section

namespace D2

theorem mark_nonnegative (p : Prop) : 0 ≤ mark p := by
  by_cases hp : p <;> simp [mark, hp]

theorem mark_square (p : Prop) : mark p * mark p = mark p := by
  by_cases hp : p <;> simp [mark, hp]

theorem mark_product {I : Type*} [Fintype I] (p : I → Prop) :
    mark (∀ i, p i) = ∏ i : I, mark (p i) := by
  classical
  by_cases h : ∀ i, p i
  · simp [mark, h]
  · rw [mark, ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mark, hi])

/-- The probability of zero hits is at most the reciprocal of the expected number of hits. -/
theorem missing_le_inv_mean {Ω X : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype X] [Nonempty X] (p : Ω → X → Prop) (μ : ℚ) (hμ : 0 < μ)
    (hmean : ∀ x : X, (𝔼 a : Ω, mark (p a x)) = μ)
    (hpair : ∀ x y : X, x ≠ y →
      (𝔼 a : Ω, mark (p a x) * mark (p a y)) = μ * μ) :
    (𝔼 a : Ω, mark (∀ x : X, ¬ p a x)) ≤ ((Fintype.card X : ℚ) * μ)⁻¹ := by
  classical
  let Y (a : Ω) : ℚ := ∑ x : X, mark (p a x)
  let m : ℚ := (Fintype.card X : ℚ) * μ
  have hm : 0 < m := mul_pos (by exact_mod_cast Fintype.card_pos) hμ
  have hY : (𝔼 a : Ω, Y a) = m := by
    simp [Y, m, Finset.expect_sum_comm, hmean]
  have hdiag (x y : X) :
      (𝔼 a : Ω, mark (p a x) * mark (p a y)) ≤ μ^2 + (if x = y then μ else 0) := by
    by_cases hxy : x = y
    · subst y
      simp [mark_square, hmean, sq_nonneg]
    · simp [hxy, hpair x y hxy, pow_two]
  have hY₂ : (𝔼 a : Ω, Y a * Y a) ≤ m^2 + m := by
    calc
      _ = ∑ x : X, ∑ y : X, (𝔼 a : Ω, mark (p a x) * mark (p a y)) := by
        simp only [Y, Finset.mul_sum, Finset.expect_sum_comm, mul_comm]
      _ ≤ ∑ x : X, ∑ y : X, (μ^2 + (if x = y then μ else 0)) := by
        exact Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hdiag x y))
      _ = _ := by
        simp [m, Finset.sum_add_distrib]
        ring
  have hcent : (𝔼 a : Ω, (Y a - m) * (Y a - m)) ≤ m := by
    have heq : (𝔼 a : Ω, (Y a - m) * (Y a - m)) = (𝔼 a : Ω, Y a * Y a) - m^2 := by
      calc
        _ = (𝔼 a : Ω, (Y a * Y a - Y a * (2 * m) + m^2)) := by
          congr 1
          funext a
          ring
        _ = _ := by
          rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul,
            hY, Fintype.expect_const]
          ring
    rw [heq]
    linarith
  have hpt (a : Ω) : mark (∀ x : X, ¬ p a x) * (m*m) ≤ (Y a - m) * (Y a - m) := by
    by_cases ha : ∀ x : X, ¬ p a x
    · have hz : Y a = 0 := by simp [Y, mark, ha]
      simp [mark, ha, hz]
    · simp [mark, ha, mul_self_nonneg]
  have hfinal : (𝔼 a : Ω, mark (∀ x : X, ¬ p a x)) * (m*m) ≤ m := by
    rw [Finset.expect_mul]
    exact (Finset.expect_le_expect (fun a _ => hpt a)).trans hcent
  have hdiv := (le_div_iff₀ (mul_pos hm hm)).2 hfinal
  have heq : m / (m * m) = m⁻¹ := by field_simp
  change _ ≤ m⁻¹
  simpa only [heq] using hdiv

end D2
