import AffineSampling
import AffineMoments
import AffineCollision

open scoped Pointwise BigOperators Classical

noncomputable section

namespace D2

variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L] [Fintype F]
variable {col : L → Γ} {n : ℕ} {ρ δ : ℚ}

/-- A color of positive density without affine shattering has complement density at most δ over a sufficiently large constant subfield. -/
theorem affine_exception_le
    (hna : NoAffine F col n) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hQ : (2 : ℚ)^n < (Fintype.card F : ℚ) * (min ρ δ)^n)
    (x y : L) (h : Γ) (hmass : ρ ≤ (𝔼 z : F, mark (col (x + z • y) = h))) :
    (𝔼 z : F, mark (col (x + z • y) ≠ h)) ≤ δ := by
  classical
  by_contra! hbad
  let γ := min ρ δ
  let b (S : Set (Fin n)) (i : Fin n) (z : F) : Prop :=
    col (x + z • y) = h ↔ i ∈ S
  let Ω := Fin n → F × F
  let p (S : Set (Fin n)) (a : Ω) (z : F) : Prop :=
    ∀ i, b S i (affineEval (a i) z)
  let density (S : Set (Fin n)) : ℚ := 𝔼 v : Fin n → F, mark (∀ i, b S i (v i))
  have hγ : 0 < γ := lt_min hρ hδ
  have hμlo (S : Set (Fin n)) : γ^n ≤ density S := by
    simp only [density, mark_product]
    rw [expect_pi_product (fun i z => mark (b S i z))]
    calc
      γ^n = ∏ _i : Fin n, γ := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => hγ.le)
        intro i _
        by_cases hi : i ∈ S
        · simpa [b, hi, γ] using (min_le_left ρ δ).trans hmass
        · simpa [b, hi, γ] using (min_le_right ρ δ).trans hbad.le
  have hcard : 0 < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  have hM : ∀ S : Set (Fin n),
      (𝔼 a : Ω, mark (∀ z : F, ¬ p S a z)) ≤ ((Fintype.card F : ℚ) * γ^n)⁻¹ := by
    intro S
    have hd : 0 < density S := (pow_pos hγ _).trans_le (hμlo S)
    have hm := missing_le_inv_mean (p S) (density S) hd
      (fun z => affine_expect_one z (fun v => mark (∀ i, b S i (v i))))
      (fun _ _ hzz => affine_expect_two hzz (fun v => mark (∀ i, b S i (v i)))
        (fun v => mark (∀ i, b S i (v i))))
    exact hm.trans (inv_anti₀ (mul_pos hcard (pow_pos hγ _))
      (mul_le_mul_of_nonneg_left (hμlo S) hcard.le))
  have hall : ∃ a : Ω, ∀ S : Set (Fin n), ∃ z : F, p S a z := by
    by_contra! hnone
    have hpoint (a : Ω) : (1 : ℚ) ≤ ∑ S : Set (Fin n), mark (∀ z : F, ¬ p S a z) := by
      obtain ⟨S, hS⟩ := hnone a
      calc
        (1 : ℚ) = mark (∀ z : F, ¬ p S a z) := by simp [mark, hS]
        _ ≤ _ := Finset.single_le_sum
          (f := fun T : Set (Fin n) => mark (∀ z : F, ¬ p T a z))
          (fun _ _ => mark_nonnegative _) (Finset.mem_univ S)
    have lower : (1 : ℚ) ≤ 𝔼 a : Ω, ∑ S : Set (Fin n), mark (∀ z : F, ¬ p S a z) :=
      Finset.le_expect Finset.univ_nonempty (fun a _ => hpoint a)
    have upper :
        (𝔼 a : Ω, ∑ S : Set (Fin n), mark (∀ z : F, ¬ p S a z)) ≤
          (2 : ℚ)^n * ((Fintype.card F : ℚ) * γ^n)⁻¹ := by
      rw [Finset.expect_sum_comm]
      calc
        _ ≤ ∑ _S : Set (Fin n), ((Fintype.card F : ℚ) * γ^n)⁻¹ :=
          Finset.sum_le_sum (fun S _ => hM S)
        _ = _ := by simp [Fintype.card_set, nsmul_eq_mul]
    have hh : (2 : ℚ)^n * ((Fintype.card F : ℚ) * γ^n)⁻¹ < 1 := by
      rw [← div_eq_mul_inv]
      exact (div_lt_one (mul_pos hcard (pow_pos hγ _))).2 hQ
    exact (not_lt_of_ge (lower.trans upper)) hh
  obtain ⟨a, ha⟩ := hall
  choose u hu using ha
  apply hna
  refine ⟨fun i => x + (a i).1 • y, fun i => (a i).2 • y, fun _ => h, u, ?_⟩
  intro S i
  rw [← mul_smul, mul_comm (u S) (a i).2, add_assoc, ← add_smul]
  exact hu S i

theorem line_of_dense_colors
    (hna : NoAffine F col n) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hQ : (2 : ℚ)^n < (Fintype.card F : ℚ) * (min ρ δ)^n)
    (hdense : ∀ x y : L, ∃ h : Γ, ρ ≤ (𝔼 z : F, mark (col (x + z • y) = h))) :
    Line F col δ := by
  intro x y
  obtain ⟨h, hmass⟩ := hdense x y
  exact ⟨h, affine_exception_le hna hρ hδ hQ x y h hmass⟩

/-- A fixed collision window and affine non-shattering together yield the dominant-color bound on all affine lines. -/
theorem line_of_finite_collisions (D : Finset F)
    (hD : 1 < D.card) (hQ : 2 * D.card ≤ Fintype.card F)
    (hna : NoAffine F col n) (hδ : 0 < δ)
    (hsize : (2 : ℚ)^n < (Fintype.card F : ℚ) *
      (min ((2 * (D.card : ℚ)^2)⁻¹) δ)^n)
    (hscale : ∀ s : L, s ≠ 0 → ∀ l r : L, col (s * l) = col (s * r) ↔ col l = col r)
    (hcollision : ∀ b : L, (∀ u ∈ D, algebraMap F L u ≠ b) →
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ col (b - algebraMap F L u) = col (b - algebraMap F L v)) :
    Line F col δ := by
  have hDpos : (0 : ℚ) < (D.card : ℚ) := by
    exact_mod_cast (show 0 < D.card by omega)
  have hρ : 0 < (2 * (D.card : ℚ)^2)⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) (pow_pos hDpos _))
  exact line_of_dense_colors hna hρ hδ hsize (dense_colors_of_finite_collisions col D hD hQ
    hscale hcollision)

end D2
