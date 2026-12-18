import AffineSampling
import AffineMoments

open scoped Pointwise BigOperators Classical

noncomputable section

namespace D2

variable {F Γ : Type*} [Field F] [Fintype F]

/-- A fixed finite test set that forces a collision away from bad points yields a density lower bound for some color. -/
theorem affine_dense_of_collisions (c : F → Γ) (D : Finset F) (bad : F → Prop)
    (β : ℚ) (hbad : (𝔼 w : F, mark (bad w)) ≤ β)
    (hcollision : ∀ a : F × F, (∀ u ∈ D, ¬ bad (affineEval a u)) →
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ c (affineEval a u) = c (affineEval a v)) :
    ∃ h : Γ, 1 - (D.card : ℚ) * β ≤ (D.card : ℚ)^2 * (𝔼 w : F, mark (c w = h)) := by
  classical
  let B (a : F × F) (u : F) : ℚ := mark (bad (affineEval a u))
  let C (a : F × F) (u v : F) : ℚ :=
    if u = v then 0 else mark (c (affineEval a u) = c (affineEval a v))
  let M (w : F) : ℚ := 𝔼 z : F, mark (c z = c w)
  have hB (a : F × F) (u : F) : 0 ≤ B a u := mark_nonnegative _
  have hC (a : F × F) (u v : F) : 0 ≤ C a u v := by
    by_cases h : u = v <;> simp [C, h, mark_nonnegative]
  have hpoint (a : F × F) : (1 : ℚ) ≤ (∑ u ∈ D, B a u) + (∑ u ∈ D, ∑ v ∈ D, C a u v) := by
    by_cases h : ∀ u ∈ D, ¬ bad (affineEval a u)
    · obtain ⟨u, hu, v, hv, huv, heq⟩ := hcollision a h
      have hs : (1 : ℚ) ≤ ∑ v ∈ D, C a u v := by
        calc
          (1 : ℚ) = C a u v := by simp [C, huv, heq, mark]
          _ ≤ _ := Finset.single_le_sum (fun w _ => hC a u w) hv
      have hs' : (1 : ℚ) ≤ ∑ u ∈ D, ∑ v ∈ D, C a u v :=
        hs.trans (Finset.single_le_sum
          (fun z _ => Finset.sum_nonneg (fun w _ => hC a z w)) hu)
      exact hs'.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun u _ => hB a u)))
    · push Not at h
      obtain ⟨u, hu, hbu⟩ := h
      have hs : (1 : ℚ) ≤ ∑ u ∈ D, B a u := by
        calc
          (1 : ℚ) = B a u := by simp [B, hbu, mark]
          _ ≤ _ := Finset.single_le_sum (fun w _ => hB a w) hu
      exact hs.trans (le_add_of_nonneg_right
        (Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun w _ => hC a z w))))
  have hsum : (1 : ℚ) ≤ (∑ u ∈ D, 𝔼 a : F × F, B a u) +
      (∑ u ∈ D, ∑ v ∈ D, 𝔼 a : F × F, C a u v) := by
    have H := Finset.le_expect Finset.univ_nonempty (fun a _ => hpoint a)
    simpa only [Finset.expect_add_distrib, Finset.expect_sum_comm] using H
  have hBsum : (∑ u ∈ D, 𝔼 a : F × F, B a u) ≤ (D.card : ℚ) * β := by
    calc
      _ ≤ ∑ _u ∈ D, β := by
        apply Finset.sum_le_sum
        intro u _
        exact (affine_single_expect u (fun w => mark (bad w))).le.trans hbad
      _ = _ := by simp [nsmul_eq_mul]
  have havg : 0 ≤ 𝔼 w : F, M w := by
    apply Finset.expect_nonneg
    intro a _
    exact Finset.expect_nonneg (fun _ _ => mark_nonnegative _)
  have hCsum : (∑ u ∈ D, ∑ v ∈ D, 𝔼 a : F × F, C a u v) ≤
      (D.card : ℚ)^2 * (𝔼 w : F, M w) := by
    calc
      _ ≤ ∑ _u ∈ D, ∑ _v ∈ D, (𝔼 w : F, M w) := by
        apply Finset.sum_le_sum
        intro u _
        apply Finset.sum_le_sum
        intro v _
        by_cases h : u = v
        · simpa [C, h] using havg
        · simp only [C, ite_eq_right h]
          rw [affine_pair_expect h (fun w z => mark (c w = c z))]
          apply le_of_eq
          apply Finset.expect_congr rfl
          intro w _
          unfold M
          apply Finset.expect_congr rfl
          intro z _
          congr 1
          exact propext eq_comm
      _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]
  have hfull : 1 ≤ (D.card : ℚ) * β + (D.card : ℚ)^2 * (𝔼 w : F, M w) :=
    hsum.trans (add_le_add hBsum hCsum)
  obtain ⟨w, _, hw⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty
    (le_refl (𝔼 w : F, M w))
  refine ⟨c w, ?_⟩
  have hle := mul_le_mul_of_nonneg_left hw (sq_nonneg (D.card : ℚ))
  change 1 - (D.card : ℚ) * β ≤ (D.card : ℚ)^2 * M w
  linarith

variable {L : Type*} [Field L] [Algebra F L]

private theorem affine_zero_mass (x y : L) (hy : y ≠ 0) :
    (𝔼 z : F, mark (x + z • y = 0)) ≤ (Fintype.card F : ℚ)⁻¹ := by
  classical
  have hinj : Function.Injective (fun z : F => x + z • y) := by
    intro a b hab
    have hs : a • y = b • y := add_left_cancel hab
    have hz : (a - b) • y = 0 := by rw [sub_smul, hs, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hy)
  have hpt (u v : F) (hu : x + u • y = 0) (hv : x + v • y = 0) : u = v :=
    hinj (hu.trans hv.symm)
  change (𝔼 z : F, if x + z • y = 0 then (1 : ℚ) else 0) ≤ _
  rw [Fintype.expect_ite_zero _ hpt 1]
  split <;> simp [inv_nonneg]

/-- Collisions on translates of power cosets, together with scaling invariance of colors, yield a high-density color on every affine line. -/
theorem dense_colors_of_finite_collisions (col : L → Γ) (D : Finset F)
    (hD : 1 < D.card) (hQ : 2 * D.card ≤ Fintype.card F)
    (hscale : ∀ s : L, s ≠ 0 → ∀ l r : L, col (s * l) = col (s * r) ↔ col l = col r)
    (hcollision : ∀ b : L, (∀ u ∈ D, algebraMap F L u ≠ b) →
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ col (b - algebraMap F L u) = col (b - algebraMap F L v)) :
    ∀ x y : L, ∃ h : Γ,
      (2 * (D.card : ℚ)^2)⁻¹ ≤ 𝔼 z : F, mark (col (x + z • y) = h) := by
  intro x y
  classical
  have hD' : (1 : ℚ) < (D.card : ℚ) := by exact_mod_cast hD
  have hDpos : 0 < (D.card : ℚ) := by linarith
  have hden : 0 < 2 * (D.card : ℚ)^2 := mul_pos (by norm_num) (pow_pos hDpos _)
  by_cases hy : y = 0
  · subst y
    refine ⟨col x, ?_⟩
    calc
      (2 * (D.card : ℚ)^2)⁻¹ ≤ 1 := (inv_le_one₀ hden).2 (by nlinarith)
      _ = _ := by simp [mark]
  let c : F → Γ := fun z => col (x + z • y)
  let bad : F → Prop := fun z => x + z • y = 0
  obtain ⟨h, hh⟩ := affine_dense_of_collisions c D bad _ (affine_zero_mass x y hy) (by
    intro a hgood
    by_cases ht : a.2 = 0
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hD
      exact ⟨u, hu, v, hv, huv, by simp [c, affineEval, ht]⟩
    · let s := -(a.2 • y)
      let b := (x + a.1 • y) / s
      have hs : s ≠ 0 := neg_ne_zero.mpr (smul_ne_zero ht hy)
      have hsb : s * b = x + a.1 • y := by
        unfold b
        rw [mul_comm, div_mul_cancel₀ _ hs]
      have hcoord (u : F) : x + affineEval a u • y = s * (b - algebraMap F L u) := by
        rw [mul_sub, hsb]
        simp only [affineEval, s, Algebra.smul_def, map_add, map_mul]
        ring
      have hno (u : F) (hu : u ∈ D) : algebraMap F L u ≠ b := by
        intro he
        have hz := hgood u hu
        apply hz
        change x + affineEval a u • y = 0
        rw [hcoord, he, sub_self, mul_zero]
      obtain ⟨u, hu, v, hv, huv, heq⟩ := hcollision b hno
      refine ⟨u, hu, v, hv, huv, ?_⟩
      unfold c
      rw [hcoord u, hcoord v, hscale s hs]
      exact heq)
  have hFpos : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  have hQ' : (2 : ℚ) * (D.card : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast hQ
  have hhalf : (D.card : ℚ) * (Fintype.card F : ℚ)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hFpos]
    linarith
  refine ⟨h, ?_⟩
  change (2 * (D.card : ℚ)^2)⁻¹ ≤ 𝔼 z : F, mark (c z = h)
  rw [inv_eq_one_div, div_le_iff₀ hden]
  nlinarith

end D2
