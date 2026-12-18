import Means
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators Pointwise Classical
open Submodule Finset
noncomputable section
namespace D2
variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L] [Fintype F]
variable {A B W : Submodule F L}

variable {col : L → Γ} {δ : ℚ}

def miss (a b : Γ) := mark (a ≠ b)

theorem miss_tr (a b c : Γ) : miss a b ≤ miss a c + miss b c := by
  unfold miss mark
  split_ifs <;> norm_num; grind

@[simp] theorem miss_self (a : Γ) : miss a a = 0 := by simp [miss, mark]
theorem miss_ne {a b : Γ} (e : a ≠ b) : miss a b = 1 := by simp [miss, mark, e]
theorem miss_sym (a b : Γ) : miss a b = miss b a := by simp [miss, ne_comm]
theorem miss_le (a b : Γ) : miss a b ≤ 1 := by unfold miss mark; split <;> norm_num

theorem miss_both (a b : Γ) (h : a ≠ b) (c : Γ) :
    1 ≤ miss c a + miss c b := by
  simpa only [miss_ne h, miss_sym a c, miss_sym b c] using miss_tr a b c

/-- Sample a shared random shift along the line before comparing adjacent points. -/
theorem shift_miss (hl : Line F col δ) (h : W.FG) {b : L} (hb : b ∈ W) :
    av W (fun a => miss (col a) (col (a+b))) ≤ 2*δ := by
  let f (x : L) := miss (col x) (col (x+b))
  have e : av W f = av W (fun x => 𝔼 a : F, f (x+a • b)) := by
    symm
    rw [av_exp h]
    refine Eq.trans ?_ (Fintype.expect_const (ι := F) _)
    exact expect_congr rfl (fun a _ => av_shift h (W.smul_mem a hb) _)
  rw [e]
  refine av_le h ?_
  intro x _
  obtain ⟨c,hc⟩ := hl x b
  let g (a : F) := miss (col (x + a • b)) c
  have he : (𝔼 a : F, g (a+1)) = (𝔼 a : F, g a) :=
    Fintype.expect_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  change (𝔼 a : F, g a) ≤ δ at hc
  calc
    _ ≤ 𝔼 a : F, (g a + g (a+1)) := by
      apply expect_le_expect
      intro a _
      dsimp [f, g]
      rw [add_smul, one_smul, ← add_assoc]
      exact miss_tr _ _ _
    _ ≤ 2*δ := by rw [expect_add_distrib, he]; linarith

theorem has_majority (hl : Line F col δ) (h : W.FG) :
    ∃ c, av W (fun x => miss (col x) c) ≤ 2*δ := by
  have p : av W (fun b => av W fun a => miss (col a) (col (a+b))) ≤ 2*δ :=
    av_le h fun _ hb => shift_miss hl h hb
  rw [av_comm h h] at p
  have q : av W (fun a => av W fun b => miss (col b) (col a)) ≤ 2*δ := by
    refine le_trans (le_of_eq (av_congr h ?_)) p
    intro a ha
    symm
    refine Eq.trans ?_ (av_shift h ha (fun b => miss (col b) (col a)))
    exact av_congr h fun b _ => by rw [add_comm a, miss_sym]
  obtain ⟨a, _, ha⟩ := av_some h q
  exact ⟨col a,ha⟩

def chief (hl : Line F col δ) (W : Submodule F L) : Γ :=
  if h : W.FG then Classical.choose (has_majority hl h) else col 0

theorem chief_le (hl : Line F col δ) (h : W.FG) :
    av W (fun a => miss (col a) (chief hl W)) ≤ 2*δ := by
  simpa only [chief, dite_eq_left h] using Classical.choose_spec (has_majority hl h)


theorem av_field_mul (h : W.FG) {t : F} (ht : t ≠ 0) (f : L → ℚ) :
    av W (fun w => f (t • w)) = av W f := by
  let := finW h
  rw [av_repr h, av_repr h]
  exact Fintype.expect_equiv (Equiv.smulRight ht : W ≃ W) (fun w => f (t • w.val)) (fun w => f w.val) (fun w => rfl)

/-- Pointwise voting over w agrees with the dominant color of the full sum space on a strict majority. -/
theorem vote (hl : Line F col δ) (hA : A.FG) (hW : W.FG) :
    av W (fun w => miss (chief hl (A ⊔ F ∙ w)) (chief hl (A ⊔ W))) ≤
      4*δ + 1/(Fintype.card F : ℚ) := by
  let C := chief hl
  let f (x : L) := miss (col x) (C (A ⊔ W))
  have per (w : L) : miss (C (A ⊔ F ∙ w)) (C (A ⊔ W)) ≤
      2*δ + av (A ⊔ F ∙ w) f := by
    have hS := hA.sup (fg_span_singleton w)
    have h := chief_le hl hS
    refine le_trans ?_ (add_le_add_left h (av (A ⊔ F ∙ w) f))
    rw [← av_add hS]
    refine le_av hS ?_
    intro x _
    dsimp [f,C]
    simpa only [miss_sym (chief hl (A ⊔ F ∙ w)) (col x),
      miss_sym (chief hl (A ⊔ W)) (col x)] using
      miss_tr (chief hl (A ⊔ F ∙ w)) (chief hl (A ⊔ W)) (col x)
  have g (t : F) : av W (fun w => av A (fun a => f (a + t • w))) ≤
      2*δ + (if t=0 then 1 else 0) := by
    rw [av_comm hW hA]
    by_cases ht : t = 0
    · have hd := chief_le hl hA
      have hz : 0 ≤ 2*δ := le_trans (le_av hA (fun a _ => by
        unfold miss mark; split <;> norm_num)) hd
      rw [ite_eq_left ht]
      exact le_trans (av_le hA fun _ _ => av_le hW fun _ _ => miss_le _ _)
        (le_add_of_nonneg_left hz)
    · rw [ite_eq_right ht, add_zero]
      have hd := chief_le hl (hA.sup hW)
      rw [av_sup hA hW] at hd
      exact le_trans (le_of_eq (av_congr hA fun a _ =>
        av_field_mul hW ht (fun w => f (a+w)))) hd
  have hw : av W (fun w => av (A ⊔ F ∙ w) f) ≤ 2*δ+1/(Fintype.card F:ℚ) := by
    simp only [av_sup hA (fg_span_singleton _), av_line, av_exp hA, av_exp hW]
    refine le_trans (expect_le_expect fun a _ => g a) ?_
    rw [expect_add_distrib, Fintype.expect_const, expect_eq_sum_div_card]
    simp
  apply le_trans (av_mono hW fun w _ => per w)
  rw [av_add hW, av_const hW]
  linarith


theorem chief_same_add (hl : Line F col δ) (hd : 4*δ+1/(Fintype.card F:ℚ) < 1/2)
    (hA : A.FG) (hB : B.FG) (hW : W.FG) (he : Eqv (chief hl) A B) :
    chief hl (A ⊔ W) = chief hl (B ⊔ W) := by
  by_contra hn
  have bad : 1 ≤ av W (fun w =>
      miss (chief hl (A ⊔ F ∙ w)) (chief hl (A ⊔ W)) +
      miss (chief hl (B ⊔ F ∙ w)) (chief hl (B ⊔ W))) := by
    refine le_av hW fun w _ => ?_
    rw [he w]
    exact miss_both _ _ hn _
  rw [av_add hW] at bad
  linarith [vote hl hA hW, vote hl hB hW]

theorem add_agree (hl : Line F col δ) (hd : 4*δ+1/(Fintype.card F:ℚ) < 1/2)
    (hA : A.FG) (hB : B.FG) (hW : W.FG) (he : Eqv (chief hl) A B) :
    Eqv (chief hl) (A ⊔ W) (B ⊔ W) := by
  intro t
  rw [sup_assoc, sup_assoc]
  exact chief_same_add hl hd hA hB (hW.sup (fg_span_singleton t)) he

/-- Uses only multiplicative color preservation and cancellation on nonzero colors. -/
structure ColourLaw (col : L → Γ) : Prop where
  scale : ∀ (x a b : L), col a = col b → col (x*a) = col (x*b)
  cancel : ∀ (x a : L), a ≠ 0 → col (x*a) = col a → col x = col 1

def twoErr (hl : Line F col δ) (W : Submodule F L) (x w : L) :=
  miss (col w) (chief hl W) + miss (col (x*w)) (chief hl (x • W))

theorem two_bound (hl : Line F col δ) (hW : W.FG) (x : L) :
    av W (twoErr hl W x) ≤ 4*δ := by
  have h1 := chief_le hl hW
  have h2 := chief_le hl (fg_scale hW x)
  rw [av_scale hW] at h2
  unfold twoErr
  rw [av_add hW]
  linarith

theorem two_good (hl : Line F col δ) (x a : L) (h : twoErr hl W x a < 1) :
    col a = chief hl W ∧ col (x*a) = chief hl (x • W) := by
  unfold twoErr miss mark at h
  split_ifs at h <;> grind

theorem one_good (hl : Line F col δ) (hd : 8*δ < 1)
    (hW : W.FG) (x : L) : ∃ a, col a = chief hl W ∧ col (x*a) = chief hl (x • W) := by
  obtain ⟨a,_,ha⟩ := av_some hW (two_bound hl hW x)
  exact ⟨a, two_good hl x a (by linarith)⟩

theorem same_scale (hl : Line F col δ) (hd : 8*δ < 1) (law : ColourLaw col)
    (hA : A.FG) (hB : B.FG) (he : chief hl A = chief hl B) (x : L) :
    chief hl (x • A) = chief hl (x • B) := by
  obtain ⟨a,h1,h2⟩ := one_good hl hd hA x
  obtain ⟨b,h3,h4⟩ := one_good hl hd hB x
  rw [← h2, ← h4]
  exact law.scale _ _ _ (h1.trans (he.trans h3.symm))

theorem scale_agree (hl : Line F col δ) (hd : 8*δ < 1) (law : ColourLaw col)
    (hA : A.FG) (hB : B.FG) (he : Eqv (chief hl) A B) (x : L) :
    Eqv (chief hl) (x • A) (x • B) := by
  intro t
  by_cases hx : x=0
  · rw [hx]
    have em (V : Submodule F L) : (0:L) • V = ⊥ := by
      ext a
      simp
    rw [em, em]
  have hs := fg_span_singleton (R := F) (x⁻¹*t)
  have p := same_scale hl hd law (hA.sup hs) (hB.sup hs) (he _) x
  rwa [Submodule.smul_sup', Submodule.smul_sup', smul_span, Set.smul_set_singleton,
    smul_eq_mul, mul_inv_cancel_left₀ hx] at p

theorem unit_agree (hl : Line F col δ) (hd : 8*δ < 1) (law : ColourLaw col)
    (hW : W.FG) (hn : W ≠ ⊥) (x : L) (he : chief hl (x • W) = chief hl W) :
    col x = col 1 := by
  obtain ⟨b,hb,hne⟩ := W.ne_bot_iff.mp hn
  let f := twoErr hl W x
  have h : av W (fun w => f w + f (w+b)) ≤ 8*δ := by
    rw [av_add hW, av_shift hW hb]
    have hk : av W f ≤ 4*δ := two_bound hl hW x
    linarith
  obtain ⟨a,_,ha⟩ := av_some hW h
  have non (z : L) : 0 ≤ f z := by
    unfold f twoErr miss mark
    split_ifs <;> norm_num
  obtain ⟨z,hz,hg⟩ : ∃ z : L, z ≠ 0 ∧ f z < 1 := by
    by_cases hz : a = 0
    · exact ⟨a+b,by simpa only [hz,zero_add],by linarith [non a]⟩
    · exact ⟨a,hz,by linarith [non (a+b)]⟩
  obtain ⟨h1,h2⟩ := two_good hl x z hg
  exact law.cancel x z hz (h2.trans (he.trans h1.symm))

end D2
