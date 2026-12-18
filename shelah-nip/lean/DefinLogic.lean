import Kummer
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.Tactic

open FirstOrder FirstOrder.Language
open scoped BigOperators Classical
noncomputable section

namespace D2

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {L I J : Type*} [Field L] {A : Set L}

theorem ring_term_var (i : I) : A.TermDefinable ring (fun v : I → L => v i) :=
  ⟨Term.var i, rfl⟩

theorem ring_term_const {a : L} (ha : a ∈ A) :
    A.TermDefinable ring (fun _ : I → L => a) := by
  refine ⟨(ring.con (⟨a,ha⟩ : A)).term, ?_⟩
  funext v
  simp

theorem ring_term_zero : A.TermDefinable ring (fun _ : I → L => (0 : L)) := by
  refine ⟨(ring.lhomWithConstants A).onTerm 0, ?_⟩
  funext v
  simp

theorem ring_term_one : A.TermDefinable ring (fun _ : I → L => (1 : L)) := by
  refine ⟨(ring.lhomWithConstants A).onTerm 1, ?_⟩
  funext v
  simp

theorem ring_term_add {f g : (I → L) → L} (hf : A.TermDefinable ring f)
    (hg : A.TermDefinable ring g) : A.TermDefinable ring (fun v => f v + g v) := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨t, rfl⟩ := hg
  refine ⟨((ring.lhomWithConstants A).onFunction FirstOrder.Ring.addFunc).apply₂ s t, ?_⟩
  funext v
  rw [Term.realize_functions_apply₂, LHom.map_onFunction]
  simp

theorem ring_term_mul {f g : (I → L) → L} (hf : A.TermDefinable ring f)
    (hg : A.TermDefinable ring g) : A.TermDefinable ring (fun v => f v * g v) := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨t, rfl⟩ := hg
  refine ⟨((ring.lhomWithConstants A).onFunction FirstOrder.Ring.mulFunc).apply₂ s t, ?_⟩
  funext v
  rw [Term.realize_functions_apply₂, LHom.map_onFunction]
  simp

theorem ring_term_neg {f : (I → L) → L} (hf : A.TermDefinable ring f) :
    A.TermDefinable ring (fun v => -(f v)) := by
  obtain ⟨t, rfl⟩ := hf
  refine ⟨((ring.lhomWithConstants A).onFunction FirstOrder.Ring.negFunc).apply₁ t, ?_⟩
  funext v
  rw [Term.realize_functions_apply₁, LHom.map_onFunction]
  simp

theorem ring_term_sub {f g : (I → L) → L} (hf : A.TermDefinable ring f)
    (hg : A.TermDefinable ring g) : A.TermDefinable ring (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg] using ring_term_add hf (ring_term_neg hg)

theorem ring_term_pow {f : (I → L) → L} (hf : A.TermDefinable ring f) (q : ℕ) :
    A.TermDefinable ring (fun v => f v ^ q) := by
  induction q with
  | zero => simpa only [pow_zero] using (ring_term_one (A := A) (I := I))
  | succ i hi => simpa only [pow_succ] using ring_term_mul hi hf

theorem ring_term_sum (D : Finset J) {f : J → (I → L) → L}
    (hf : ∀ i ∈ D, A.TermDefinable ring (f i)) :
    A.TermDefinable ring (fun v => ∑ i ∈ D, f i v) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (ring_term_zero (A := A) (I := I))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    apply ring_term_add (hf i (Finset.mem_insert_self i S))
    exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem ring_term_comp_index (j : I → J) {f : (I → L) → L}
    (hf : A.TermDefinable ring f) : A.TermDefinable ring (fun v : J → L => f (v ∘ j)) := by
  obtain ⟨s, rfl⟩ := hf
  refine ⟨s.relabel j, ?_⟩
  funext v
  simp

theorem ring_eq_definable {f g : (I → L) → L}
    (hf : A.TermDefinable ring f) (hg : A.TermDefinable ring g) :
    A.Definable ring {v | f v = g v} := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨t, rfl⟩ := hg
  refine ⟨s.equal t, ?_⟩
  ext v
  simp

theorem ring_neq_definable {f g : (I → L) → L}
    (hf : A.TermDefinable ring f) (hg : A.TermDefinable ring g) :
    A.Definable ring {v | f v ≠ g v} :=
  (ring_eq_definable hf hg).compl

theorem ring_kth_definable {f g : (I → L) → L}
    (hf : A.TermDefinable ring f) (hg : A.TermDefinable ring g) (q : ℕ) :
    A.Definable ring {v | kth q (f v) = kth q (g v)} := by
  have ht := ring_term_var (A := A) (Sum.inr () : I ⊕ Unit)
  have hz := ring_neq_definable ht (ring_term_zero (A := A) (I := I ⊕ Unit))
  have hp := ring_eq_definable (ring_term_comp_index Sum.inl hf)
    (ring_term_mul (ring_term_comp_index Sum.inl hg) (ring_term_pow ht q))
  have hd := (hz.inter hp).exists_of_finite
  convert hd using 1
  ext v
  simp only [Set.mem_ofPred_eq, kth_eq, Set.mem_inter_iff, Sum.elim_inr, Sum.elim_comp_inl]
  constructor
  · rintro ⟨t, ht0, he⟩
    exact ⟨fun _ => t, ht0, he⟩
  · rintro ⟨t, ht0, he⟩
    exact ⟨t (), ht0, he⟩

/-- Average error over finitely many trials being strictly below a threshold is expressed by finite unions and intersections. -/
theorem ring_expect_lt_definable {T : Type*} [Fintype T]
    (P : T → (I → L) → Prop) (hP : ∀ t, A.Definable ring {v | P t v}) (ε : ℚ) :
    A.Definable ring {v | (𝔼 t : T, mark (¬ P t v)) < ε} := by
  classical
  let Good := {s : Set T // (𝔼 t : T, mark (t ∈ s)) < ε}
  let S (g : Good) : Set (I → L) := ⋂ t : (g.1ᶜ : Set T), {v | P t v}
  have hS (g : Good) : A.Definable ring (S g) :=
    Set.definable_iInter_of_finite fun t => hP t
  convert Set.definable_iUnion_of_finite hS using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Set.mem_iInter]
  constructor
  · intro h
    exact ⟨⟨{t | ¬ P t v}, h⟩, fun t => Classical.not_not.mp t.2⟩
  · rintro ⟨g, hg⟩
    apply lt_of_le_of_lt ?_ g.2
    apply Finset.expect_le_expect
    intro t _
    by_cases ht : t ∈ g.1
    · simp [mark, ht]; split <;> norm_num
    · have hp := hg ⟨t, ht⟩
      simp [mark, ht, hp]

end D2
