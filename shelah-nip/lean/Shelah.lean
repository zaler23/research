import DirectCore
import CoordinatesAS
import Hensel

/-! Shelah's conjecture on NIP fields of positive characteristic. -/
open FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
namespace D2
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A valuation is trivial on each finite subfield. -/
theorem finite_in_valuation (V : ValuationSubring K) (U : Subfield K) [Fintype U] :
    (U : Set K) ⊆ (V : Set K) := by
  intro x hx
  rcases V.mem_or_inv_mem x with hv | hv
  · exact hv
  by_cases h : x = 0
  · rw [h]; exact V.zero_mem
  let a : U := ⟨x, hx⟩
  have ha : a ≠ 0 := fun hh => h (congrArg Subtype.val hh)
  have hm : (x⁻¹)^(Fintype.card U - 1) = 1 := by
    have hu := FiniteField.pow_card_sub_one_eq_one a⁻¹ (inv_ne_zero ha)
    exact congrArg Subtype.val hu
  have hcard : 1 < Fintype.card U := Fintype.one_lt_card
  have heq : (x⁻¹)^(Fintype.card U - 2) = x := by
    apply mul_right_cancel₀ (inv_ne_zero h)
    rw [← pow_succ, show Fintype.card U - 2 + 1 = Fintype.card U - 1 by omega,
        hm,mul_inv_cancel₀ h]
  exact heq ▸ V.pow_mem hv (Fintype.card U - 2)

include p in
theorem algebra_rich [Infinite K] (h : RingNIP K) (V : ValuationSubring K)
    {E : Type u} [Field E] [Algebra K E] {S : Subring E}
    (le : ∀ x ∈ V, algebraMap K E x ∈ S) : Rich S := by
  intro N
  obtain ⟨U,I,hu⟩ := entrance_largeConstants K (as_surjective (p:=p) h) (N+1)
  let : Fintype U := I
  refine ⟨U.map (algebraMap K E), (points U).image (algebraMap K E), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp hx
    exact le y (finite_in_valuation V U hy)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Subfield.mem_map.mpr ⟨y,points_mem U _ hy,rfl⟩
  · rw [Finset.card_image_of_injective _ (algebraMap K E).injective,points_card]
    exact hu

include p in
theorem definable_valuation_henselian [Infinite K] (h : RingNIP K)
    (V : ValuationSubring K) (hr : (Set.univ : Set K).Definable₁ ring (V : Set K)) :
    HenselianLocalRing V := by
  apply henselian_of_finite_extension_local V.toSubring V.mem_or_inv_mem
  intro E _ _ _ S le hS
  let : CharP E p := (Algebra.charP_iff K E p).mp inferInstance
  obtain ⟨n,c,hc⟩ := hS
  have hno := algebra_as_bound (p:=p) (R:=V.toSubring) h hr c hc
  exact as_local_of_pattern hno (algebra_rich (p:=p) h V le)

include p in
/-- An infinite NIP field of positive characteristic which is not separably
closed admits a nontrivial henselian valuation with a valuation ring definable
using finitely many parameters in the language of rings. -/
theorem shelah_positive [Infinite K] (h : RingNIP K) (hns : ¬ IsSepClosed K) :
    ∃ V : ValuationSubring K, V.valuation.IsNontrivial ∧ HenselianLocalRing V ∧
      ∃ S : Finset K, (S : Set K).Definable₁ ring (V : Set K) := by
  have has : ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E],
      ∀ a : E, ∃ x : E, x^p-x=a := by
    intro E _ _ _
    let : CharP E p := (Algebra.charP_iff K E p).mp inferInstance
    let : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
    exact as_surjective h.extension
  obtain ⟨L,fieldL,algL,finL,q,tower,hproper⟩ := exists_kummer_tower hns has
  let : Field L := fieldL
  let : Algebra K L := algL
  let : FiniteDimensional K L := finL
  let : CharP L p := (Algebra.charP_iff K L p).mp inferInstance
  let : Infinite L := Infinite.of_injective _ (algebraMap K L).injective
  obtain ⟨R,hr,hR,_,hv⟩ := direct_core h.extension q tower hproper
  let V := restrictedValuationSubring (K:=K) R hv
  have hV : (Set.univ : Set K).Definable₁ ring (V : Set K) := restrict_def R hr
  have hh := definable_valuation_henselian (p:=p) h V hV
  obtain ⟨S,_,hs⟩ := Set.definable_iff_finitely_definable.mp hV
  exact ⟨V,restrictedValuationSubring_nontrivial R hR hv,hh,S,hs⟩

end D2
#print D2.RingNIP
#check D2.shelah_positive
#print axioms D2.definable_valuation_henselian
#print axioms D2.shelah_positive

