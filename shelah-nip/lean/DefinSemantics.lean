import Kummer
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

open scoped BigOperators Pointwise Classical
open Submodule
noncomputable section

namespace D2

variable {F L I : Type*} [Field F] [Field L] [Algebra F L] [Fintype F]
variable [Fintype I] [DecidableEq I]

def tupleSpan (F : Type*) [Field F] [Algebra F L] (v : I → L) : Submodule F L :=
  span F (Set.range v)

def tupleLin (v : I → L) (a : I → F) : L :=
  ∑ i : I, a i • v i

omit [Fintype F] [DecidableEq I] in
theorem tupleSpan_fg (v : I → L) : (tupleSpan F v).FG :=
  fg_span (Set.finite_range _)

omit [Fintype F] [Fintype I] [DecidableEq I] in
theorem tupleSpan_ne_bot (v : I → L) : tupleSpan F v ≠ ⊥ ↔ ∃ i, v i ≠ 0 := by
  simp [tupleSpan, span_eq_bot, not_forall]

theorem av_tupleSpan (v : I → L) (f : L → ℚ) :
    av (tupleSpan F v) f = 𝔼 a : I → F, f (tupleLin v a) := by
  apply av_image (tupleSpan_fg v) (tupleLin v) _ _ f
  · intro a b
    simp [tupleLin, add_smul, Finset.sum_add_distrib]
  · intro x
    exact mem_span_range_iff_exists_fun F

def tupleTestLeft (v : I → L) (x t : L) (a : (I → F) × ((I → F) × F)) : L :=
  tupleLin v a.1 + x * tupleLin v a.2.1 + a.2.2 • t

def tupleTestRight (v : I → L) (t : L) (a : (I → F) × F) : L :=
  tupleLin v a.1 + a.2 • t

theorem av_tupleTestLeft (v : I → L) (x t : L) (f : L → ℚ) :
    av ((tupleSpan F v ⊔ x • tupleSpan F v) ⊔ F ∙ t) f =
      𝔼 a : (I → F) × ((I → F) × F), f (tupleTestLeft v x t a) := by
  have hW := tupleSpan_fg (F := F) v
  rw [av_sup (hW.sup (fg_scale hW x)) (fg_span_singleton _), av_sup hW (fg_scale hW x)]
  simp only [av_scale hW x, av_tupleSpan, av_line]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro a _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem av_tupleTestRight (v : I → L) (t : L) (f : L → ℚ) :
    av (tupleSpan F v ⊔ F ∙ t) f =
      𝔼 a : (I → F) × F, f (tupleTestRight v t a) := by
  rw [av_sup (tupleSpan_fg v) (fg_span_singleton _)]
  simp only [av_line, av_tupleSpan]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

variable {q : ℕ} {δ : ℚ} {W : Submodule F L}

theorem chief_eq_iff_miss_lt (hl : Line F (kth (L := L) q) δ) (hδ : 2*δ < 1/2)
    (hW : W.FG) (h : L) :
    chief hl W = kth q h ↔ av W (fun z => miss (kth q z) (kth q h)) < 1/2 := by
  constructor
  · intro hEq
    rw [← hEq]
    exact (chief_le hl hW).trans_lt hδ
  · intro hm
    by_contra hne
    have hs := le_av hW (fun z _ => miss_both _ _ hne (kth q z))
    rw [av_add hW] at hs
    linarith [chief_le hl hW]

theorem chief_kth_representative (hl : Line F (kth (L := L) q) δ)
    (hδ : 2*δ < 1/2) (hW : W.FG) : ∃ h : L, kth q h = chief hl W := by
  obtain ⟨h, _, hh⟩ := av_some hW (chief_le hl hW)
  refine ⟨h, ?_⟩
  by_contra hne
  rw [miss_ne hne] at hh
  linarith

theorem tuple_equiv_iff (hl : Line F (kth (L := L) q) δ) (hδ : 2*δ < 1/2)
    (x : L) (v : I → L) :
    Eqv (chief hl) (tupleSpan F v ⊔ x • tupleSpan F v) (tupleSpan F v) ↔
      ∀ t : L, ∃ h : L,
        (𝔼 a : (I → F) × ((I → F) × F), miss (kth q (tupleTestLeft v x t a)) (kth q h)) < 1/2 ∧
        (𝔼 a : (I → F) × F, miss (kth q (tupleTestRight v t a)) (kth q h)) < 1/2 := by
  have hv := tupleSpan_fg (F := F) v
  constructor
  · intro he t
    have hWt : (tupleSpan F v ⊔ F ∙ t).FG := hv.sup (fg_span_singleton _)
    have hWxt : ((tupleSpan F v ⊔ x • tupleSpan F v) ⊔ F ∙ t).FG :=
      (hv.sup (fg_scale hv x)).sup (fg_span_singleton _)
    obtain ⟨h, hh⟩ := chief_kth_representative hl hδ hWt
    refine ⟨h, ?_, ?_⟩
    · rw [← av_tupleTestLeft v x t (fun z => miss (kth q z) (kth q h))]
      exact (chief_eq_iff_miss_lt hl hδ hWxt h).mp ((he t).trans hh.symm)
    · rw [← av_tupleTestRight v t (fun z => miss (kth q z) (kth q h))]
      exact (chief_eq_iff_miss_lt hl hδ hWt h).mp hh.symm
  · intro he t
    have hWt : (tupleSpan F v ⊔ F ∙ t).FG := hv.sup (fg_span_singleton _)
    have hWxt : ((tupleSpan F v ⊔ x • tupleSpan F v) ⊔ F ∙ t).FG :=
      (hv.sup (fg_scale hv x)).sup (fg_span_singleton _)
    obtain ⟨h, hlft, hr⟩ := he t
    rw [← av_tupleTestLeft v x t (fun z => miss (kth q z) (kth q h))] at hlft
    rw [← av_tupleTestRight v t (fun z => miss (kth q z) (kth q h))] at hr
    exact ((chief_eq_iff_miss_lt hl hδ hWxt h).mpr hlft).trans
      ((chief_eq_iff_miss_lt hl hδ hWt h).mpr hr).symm

end D2
