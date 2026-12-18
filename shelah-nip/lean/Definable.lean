import DefinLogic
import DefinSemantics

open FirstOrder FirstOrder.Language Submodule
open scoped BigOperators Pointwise Classical
noncomputable section

namespace D2

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {F L I J : Type*} [Field F] [Field L] [Algebra F L] [Fintype F]
variable {q : ℕ} {δ : ℚ}

private theorem ring_exists_elem {A : Set L} {p : (I → L) → L → Prop}
    (hp : A.Definable ring {v : (I ⊕ Unit) → L | p (v ∘ Sum.inl) (v (Sum.inr ()))}) :
    A.Definable ring {v : I → L | ∃ a : L, p v a} := by
  convert hp.exists_of_finite using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨x, hx⟩ => ⟨x (), hx⟩⟩

private theorem ring_forall_elem {A : Set L} {p : (I → L) → L → Prop}
    (hp : A.Definable ring {v : (I ⊕ Unit) → L | p (v ∘ Sum.inl) (v (Sum.inr ()))}) :
    A.Definable ring {v : I → L | ∀ a : L, p v a} := by
  convert hp.forall_of_finite using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun h f => h (f ()), fun h a => h (fun _ => a)⟩

local notation "params" => Set.range (algebraMap F L)

omit [Fintype F] in
private theorem tupleLin_term [Fintype I] (v : (J → L) → I → L)
    (hv : ∀ i, (params).TermDefinable ring (fun w => v w i)) (a : I → F) :
    (params).TermDefinable ring (fun w => tupleLin (v w) a) := by
  apply ring_term_sum
  intro i _
  simpa only [Algebra.smul_def] using
    ring_term_mul (ring_term_const (I := J) (A := params) ⟨a i, rfl⟩) (hv i)

omit [Fintype F] in
private theorem scalar_term {f : (J → L) → L} (hf : (params).TermDefinable ring f) (a : F) :
    (params).TermDefinable ring (fun w => a • f w) := by
  simpa only [Algebra.smul_def] using
    ring_term_mul (ring_term_const (I := J) (A := params) ⟨a, rfl⟩) hf

private theorem tuple_votes_definable [Fintype I] [DecidableEq I] (v : (J → L) → I → L)
    (x t h : (J → L) → L)
    (hv : ∀ i, (params).TermDefinable ring (fun w => v w i))
    (hx : (params).TermDefinable ring x) (ht : (params).TermDefinable ring t)
    (hh : (params).TermDefinable ring h) (q : ℕ) :
    (params).Definable ring {w : J → L |
      (𝔼 a : (I → F) × ((I → F) × F),
        miss (kth q (tupleTestLeft (v w) (x w) (t w) a)) (kth q (h w))) < 1/2 ∧
      (𝔼 a : (I → F) × F,
        miss (kth q (tupleTestRight (v w) (t w) a)) (kth q (h w))) < 1/2} := by
  rw [Set.ofPred_and]
  apply Set.Definable.inter
  · apply ring_expect_lt_definable
    intro a
    apply ring_kth_definable _ hh
    apply ring_term_add _ (scalar_term ht a.2.2)
    exact ring_term_add (tupleLin_term v hv a.1) (ring_term_mul hx (tupleLin_term v hv a.2.1))
  · apply ring_expect_lt_definable
    intro a
    apply ring_kth_definable _ hh
    exact ring_term_add (tupleLin_term v hv a.1) (scalar_term ht a.2)

private theorem single_arity_equiv_definable (hl : Line F (kth (L := L) q) δ)
    (hδ : 2*δ < 1/2) (k : ℕ) :
    (params).Definable ring {w : (Fin 1 ⊕ Fin k) → L |
      Eqv (chief hl)
        (tupleSpan F (w ∘ Sum.inr) ⊔ w (Sum.inl 0) • tupleSpan F (w ∘ Sum.inr))
        (tupleSpan F (w ∘ Sum.inr))} := by
  let J := Fin 1 ⊕ Fin k
  let Votes (w : J → L) (t h : L) : Prop :=
      (𝔼 a : (Fin k → F) × ((Fin k → F) × F),
        miss (kth q (tupleTestLeft (w ∘ Sum.inr) (w (Sum.inl 0)) t a)) (kth q h)) < 1/2 ∧
      (𝔼 a : (Fin k → F) × F,
        miss (kth q (tupleTestRight (w ∘ Sum.inr) t a)) (kth q h)) < 1/2
  have hvotes : (params).Definable ring {w : ((J ⊕ Unit) ⊕ Unit) → L |
      Votes (w ∘ Sum.inl ∘ Sum.inl) (w (Sum.inl (Sum.inr ()))) (w (Sum.inr ()))} :=
    tuple_votes_definable
      (fun w i => w (Sum.inl (Sum.inl (Sum.inr i)))) (fun w => w (Sum.inl (Sum.inl (Sum.inl 0))))
      (fun w => w (Sum.inl (Sum.inr ()))) (fun w => w (Sum.inr ()))
      (fun _ => ring_term_var _) (ring_term_var _) (ring_term_var _) (ring_term_var _) q
  have ht : (params).Definable ring {w : (J ⊕ Unit) → L |
      ∃ h : L, Votes (w ∘ Sum.inl) (w (Sum.inr ())) h} :=
    ring_exists_elem (p := fun w h => Votes (w ∘ Sum.inl) (w (Sum.inr ())) h) hvotes
  have he : (params).Definable ring {w : J → L | ∀ t : L, ∃ h : L, Votes w t h} :=
    ring_forall_elem (p := fun w t => ∃ h : L, Votes w t h) ht
  convert he using 1
  ext w
  exact tuple_equiv_iff hl hδ _ _

private theorem single_arity_definable (hl : Line F (kth (L := L) q) δ) (hδ : 2*δ < 1/2)
    (k : ℕ) :
    (params).Definable ring {x : Fin 1 → L |
      ∃ v : Fin k → L, tupleSpan F v ≠ ⊥ ∧
        Eqv (chief hl) (tupleSpan F v ⊔ x 0 • tupleSpan F v) (tupleSpan F v)} := by
  have hne : (params).Definable ring {w : (Fin 1 ⊕ Fin k) → L | tupleSpan F (w ∘ Sum.inr) ≠ ⊥} := by
    have hv : ∀ i : Fin k, (params).Definable ring {w : (Fin 1 ⊕ Fin k) → L | w (Sum.inr i) ≠ 0} :=
      fun _ => ring_neq_definable (ring_term_var _) ring_term_zero
    convert Set.definable_iUnion_of_finite hv using 1
    ext w
    rw [Set.mem_ofPred_eq, tupleSpan_ne_bot, Set.mem_iUnion]
    rfl
  have hd := (hne.inter (single_arity_equiv_definable hl hδ k)).exists_of_finite
  simpa [Set.mem_inter_iff] using hd

/-- For a stabilizer ring with a uniform finite generator bound, elements of the finite constant subfield suffice as ring-formula parameters. -/
theorem stable_ring_definable
    (hl : Line F (kth (L := L) q) δ) (hd : 4*δ+1/(Fintype.card F : ℚ)<1/2)
    (R : Subring L) {n : ℕ}
    (hr : ∀ x : L, x ∈ R ↔ ∃ s : Finset L, s.card < n ∧ span F (s : Set L) ≠ ⊥ ∧
      Eqv (chief hl) (span F (s : Set L) ⊔ x • span F (s : Set L)) (span F (s : Set L))) :
    (params).Definable₁ ring (R : Set L) := by
  classical
  have hδ : 2*δ < 1/2 := by
    have hQ : (0 : ℚ) ≤ 1/(Fintype.card F : ℚ) := by positivity
    linarith
  have hbound := Set.definable_iUnion_of_finite
    (fun k : Fin n => single_arity_definable hl hδ (k : ℕ))
  change (params).Definable ring {x : Fin 1 → L | x 0 ∈ R}
  convert hbound using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hr]
  constructor
  · rintro ⟨s, hs, hnz, he⟩
    let v (i : Fin s.card) : L := (s.equivFin.symm i).1
    have hgen : Set.range v = (s : Set L) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hz
        exact ⟨s.equivFin ⟨z, hz⟩, by simp [v]⟩
    exact ⟨⟨s.card, hs⟩, v, by simpa [tupleSpan, hgen] using hnz,
      by simpa [tupleSpan, hgen] using he⟩
  · rintro ⟨k, v, hnz, he⟩
    let s := Finset.univ.image v
    have hs : s.card ≤ (k : ℕ) := by
      simpa [s] using (Finset.card_image_le (s := Finset.univ) (f := v))
    have hgen : (s : Set L) = Set.range v := by simp [s]
    exact ⟨s, hs.trans_lt k.isLt, by simpa [tupleSpan, hgen] using hnz,
      by simpa [tupleSpan, hgen] using he⟩

theorem stable_ring_finitely_definable
    (hl : Line F (kth (L := L) q) δ) (hd : 4*δ+1/(Fintype.card F : ℚ)<1/2)
    (R : Subring L) {n : ℕ}
    (hr : ∀ x : L, x ∈ R ↔ ∃ s : Finset L, s.card < n ∧ span F (s : Set L) ≠ ⊥ ∧
      Eqv (chief hl) (span F (s : Set L) ⊔ x • span F (s : Set L)) (span F (s : Set L))) :
    ∃ A : Finset L, (A : Set L) ⊆ params ∧ (A : Set L).Definable₁ ring (R : Set L) :=
  Set.definable_iff_finitely_definable.mp (stable_ring_definable hl hd R hr)

end D2
