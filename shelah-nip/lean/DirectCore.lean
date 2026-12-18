import TraceHit
import Constants
import Definable
import Descent
import Entrance
import ASLocal
open FirstOrder FirstOrder.Language Submodule
open scoped Pointwise Classical
noncomputable section
namespace D2
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
variable {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]

/-- Underlying finite set of points of a finite subfield. -/
theorem points_card (U : Subfield L) [Fintype U] : (points U).card = Fintype.card U := by
  unfold points
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]

theorem points_mem (U : Subfield L) [Fintype U] : ∀ x ∈ points U, x ∈ U := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact a.property

/-- View the finite point set of U as generators of a finite-dimensional F-subspace;
    no inclusion between U and F is required. -/
theorem rich_of_evidence {F : Subfield L} {Γ : Type*} {col : L → Γ}
    {C : Submodule F L → Γ} {n : ℕ} (e : Evidence col C n)
    (hproper : ∃ x : L, x ≠ 0 ∧ col x ≠ col 1)
    (R : Subring L) (hr : Bounded C n R)
    (large : ∀ N : ℕ, ∃ (U : Subfield L) (_ : Fintype U), N ≤ Fintype.card U) :
    Rich R := by
  intro N
  obtain ⟨U,I,hU⟩ := large (N+1)
  let : Fintype U := I
  refine ⟨U,points U,?_,points_mem U,by rw [points_card]; exact hU⟩
  intro x hx
  let W := span F (U:Set L)
  have hfg : W.FG := fg_span (Set.toFinite _)
  have h1 : (1 : L) ∈ W := subset_span U.one_mem
  have hne : W ≠ ⊥ := by
    intro hh
    simp [hh] at h1
  apply e.all_stable hproper R hr hfg hne
  unfold W
  rw [Submodule.smul_span]
  apply span_mono
  rintro _ ⟨u,hu,rfl⟩
  exact U.mul_mem hx hu

/-- Directly construct the valuation ring without assuming locality of positive-characteristic NIP domains. -/
theorem direct_core [Infinite L] (h : RingNIP L) (q : ℕ) (tower : Tower L p q)
    (hq : ∃ x : L, x ≠ 0 ∧ kth q x ≠ kth q 1) :
    ∃ R : Subring L, (Set.univ : Set L).Definable₁ ring (R : Set L) ∧ R ≠ ⊤ ∧
      (∀ x : L, x ∈ R → x⁻¹ ∈ R → x ≠ 0 → kth q x = kth q 1) ∧
      (∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) := by
  obtain ⟨j,_,ht⟩ := h.trace p q
  obtain ⟨m,C,D,IC,ID,hjm,hexp,hC,hD,hCD,large⟩ := tower.extract Fact.out j
  let : Fintype C := IC
  let : Fintype D := ID
  have hit : Hit q (points D) := trace_hit C D hCD hC hD hjm hexp ht
  obtain ⟨k,_,ha⟩ := h.affine q
  obtain ⟨n,hn,htr⟩ := h.translations q
  obtain ⟨δ,N,hd,he,hb⟩ := thresholds n k (Fintype.card D) hn Fintype.one_lt_card
  obtain ⟨F,I,l,hQ⟩ := large N
  let _ : Fintype F := I
  obtain ⟨hnQ,hdQ,hδQ,hs⟩ := hb (Fintype.card F) hQ
  have hl := line_of_hit F D l ha hit hd hdQ hs
  have e := evidence_of_line hl (kth_law q) htr he hδQ
  obtain ⟨R,hr,hproper,hunit,hval⟩ := e.buildRing hn hnQ hq
  have hdef : (Set.univ : Set L).Definable₁ ring (R : Set L) :=
    Set.Definable.mono (stable_ring_definable hl hδQ R hr) (Set.subset_univ _)
  have hf := rich_of_evidence e hq R hr (entrance_largeConstants L (as_surjective (p:=p) h))
  let : IsLocalRing R := as_local (p:=p) h hdef hf
  exact ⟨R,hdef,hproper,hunit,hval (local_test_of_isLocalRing R)⟩

end D2
#print axioms D2.direct_core

