import Majority
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.GCongr
open scoped BigOperators Pointwise Classical
open Submodule Finset
noncomputable section
namespace D2
variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L] [Fintype F]
variable {col : L → Γ} {δ : ℚ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Fix a shared row offset before sampling column vectors so parameters cannot vary per pattern. -/
theorem simultaneous (hl : Line F col δ)
    (A : ι → Submodule F L) (B : κ → Submodule F L)
    (hA : ∀ i, (A i).FG) (hB : ∀ j, (B j).FG)
    (he : (Fintype.card ι : ℚ)*((Fintype.card κ : ℚ)*(2*δ)) < 1) :
    ∃ (z : ι → L) (u : κ → L), ∀ i j, col (z i + u j) = chief hl (A i ⊔ B j) := by
  let err (i : ι) (j : κ) (z u : L) := miss (col (z+u)) (chief hl (A i ⊔ B j))
  let E (i : ι) (j : κ) (z : L) := av (B j) (err i j z)
  have small (i : ι) (j : κ) : av (A i) (E i j) ≤ 2*δ := by
    have h := chief_le hl ((hA i).sup (hB j))
    rw [av_sup (hA i) (hB j)] at h
    exact h
  have row (i : ι) : ∃ z, (∑ j, E i j z) ≤ (Fintype.card κ : ℚ) * (2*δ) := by
    have hp : av (A i) (fun z => ∑ j, E i j z) ≤ (Fintype.card κ : ℚ) * (2*δ) := by
      rw [av_sum (hA i)]
      simpa only [card_univ, nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun j => av (A i) (E i j)) (2*δ) (fun j _ => small i j)
    obtain ⟨z,_,hz⟩ := av_some (hA i) hp
    exact ⟨z,hz⟩
  choose z hz using row
  have total : ∑ i, (∑ j, E i j (z i)) < 1 := by
    apply lt_of_le_of_lt _ he
    simpa only [card_univ, nsmul_eq_mul] using
      sum_le_card_nsmul univ (fun i => ∑ j, E i j (z i)) _ (fun i _ => hz i)
  have non (i : ι) (j : κ) : 0 ≤ E i j (z i) := by
    apply le_av (hB j)
    intro x _
    unfold err miss mark
    split <;> norm_num
  have cols (j : κ) : ∃ u, ∀ i, col (z i + u) = chief hl (A i ⊔ B j) := by
    have hj : ∑ i, E i j (z i) < 1 := by
      apply lt_of_le_of_lt _ total
      exact sum_le_sum fun i _ => single_le_sum (fun k _ => non i k) (mem_univ j)
    have hp : av (B j) (fun u => ∑ i, err i j (z i) u) ≤ ∑ i, E i j (z i) := by
      rw [av_sum (hB j)]
    obtain ⟨u,_,hu⟩ := av_some (hB j) hp
    refine ⟨u, fun i => ?_⟩
    by_contra hn
    have hi : 1 ≤ ∑ k, err k j (z k) u := by
      have heq : err i j (z i) u = 1 := miss_ne hn
      rw [← heq]
      apply single_le_sum _ (mem_univ i)
      intro k _
      unfold err miss mark
      split <;> norm_num
    exact (not_lt_of_ge (hi.trans hu)) hj
  choose u hu using cols
  exact ⟨z,u,fun i j => hu j i⟩


variable {n : ℕ}

theorem delete_generator (hl : Line F col δ) (hn : NoTranslate col n)
    (he : (n : ℚ)*(2^n*(2*δ)) < 1)
    (s : Finset L) (hs : s.card = n) :
    ∃ a ∈ s, Eqv (chief hl) (span F (↑s : Set L)) (span F (↑(s.erase a) : Set L)) := by
  let e : Fin n ≃ ↥s := (Finset.equivFinOfCardEq hs).symm
  let v (i : Fin n) : L := (e i).val
  let W := span F (↑s : Set L)
  let V (i : Fin n) := span F (↑(s.erase (v i)) : Set L)
  by_contra h
  have choose_t (i : Fin n) :
      ∃ t : L, chief hl (W ⊔ F ∙ t) ≠ chief hl (V i ⊔ F ∙ t) := by
    by_contra! hj
    exact h ⟨v i,(e i).property,hj⟩
  choose t ht using choose_t
  let A (i : Fin n) := V i ⊔ F ∙ t i
  let B (S : Set (Fin n)) := span F (v '' S)
  have hA (i : Fin n) : (A i).FG :=
    (fg_span (s.erase (v i)).finite_toSet).sup (fg_span_singleton _)
  have hB (S : Set (Fin n)) : (B S).FG := fg_span (Set.finite_range _ |>.subset
    (Set.image_subset_range v S))
  have hcount : (Fintype.card (Fin n) : ℚ) *
      ((Fintype.card (Set (Fin n)) : ℚ)*(2*δ)) < 1 := by
    simpa only [Fintype.card_set,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using he
  obtain ⟨z,u,hh⟩ := simultaneous hl A B hA hB hcount
  apply hn
  refine ⟨z, fun i => chief hl (W ⊔ F ∙ t i), u, ?_⟩
  intro S i
  rw [hh]
  dsimp only [A, B, V, W]
  rw [sup_right_comm, ← span_union]
  by_cases hi : i ∈ S
  · have hu : (↑(s.erase (v i)) : Set L) ∪ v '' S = ↑s := by
      ext a
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_erase, Set.mem_image]
      constructor
      · rintro (⟨_,ha⟩|⟨j,_,rfl⟩)
        · exact ha
        · exact (e j).property
      · intro ha
        by_cases ha' : a = v i
        · exact Or.inr ⟨i,hi,ha'.symm⟩
        · exact Or.inl ⟨ha',ha⟩
    rw [hu]
    exact iff_of_true rfl hi
  · have sub : v '' S ⊆ (↑(s.erase (v i)) : Set L) := by
      rintro _ ⟨j,hj,rfl⟩
      apply Finset.mem_erase.mpr
      refine ⟨fun hji => hi ?_,(e j).property⟩
      have heq : j=i := e.injective (Subtype.ext hji)
      exact heq ▸ hj
    rw [Set.union_eq_self_of_subset_right sub]
    exact iff_of_false (ht i).symm hi

theorem evidence_of_line (hl : Line F col δ) (law : ColourLaw col)
    (hn : NoTranslate col n) (he : (n : ℚ)*(2^n*(2*δ)) < 1)
    (hd : 4*δ+1/(Fintype.card F:ℚ) < 1/2) :
    Evidence col (chief hl) n := by
  have hQ : 0 < Fintype.card F := Fintype.card_pos
  have hp : (0:ℚ) < 1 / (Fintype.card F : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr hQ)
  have hδ : 8*δ < 1 := by linarith
  exact {
    add := fun hA hB hW e => add_agree hl hd hA hB hW e
    scale := fun hA hB e x => scale_agree hl hδ law hA hB e x
    unit := fun hW hw x _ e => unit_agree hl hδ law hW hw x e
    drop := delete_generator hl hn he
  }
end D2
