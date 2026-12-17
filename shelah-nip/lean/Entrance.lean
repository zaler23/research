import EntranceAS
import EntranceConstants
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! A finite extension carrying a nontrivial Kummer color and its constant
tower follows from Artin–Schreier surjectivity on finite extensions. -/

open scoped Classical
open IntermediateField Polynomial
noncomputable section

namespace D2

universe u

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem entrance_tower_of_root
    (has : ∀ a : K, ∃ x : K, x ^ p - x = a)
    {q : ℕ} (hq : q.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    Tower K p q := by
  let P := (⊥ : Subfield K)
  let : Fintype P := Subfield.fintypeBot K p
  let A := P⟮ζ⟯
  have hζint : IsIntegral P ζ := by
    refine ⟨X ^ q - C 1, monic_X_pow_sub_C 1 hq.ne_zero, ?_⟩
    simp [hζ.pow_eq_one]
  let : FiniteDimensional P A := adjoin.finiteDimensional hζint
  let : Finite A := Module.finite_of_finite P
  let C₀ := A.toSubfield
  let : Fintype C₀ := Fintype.ofFinite C₀
  let : CharP C₀ p := Subfield.charP C₀ p
  obtain ⟨e, _, hcard⟩ := FiniteField.card C₀ p
  let z : C₀ := ⟨ζ, subset_adjoin _ _ (Set.mem_singleton ζ)⟩
  have hz : IsPrimitiveRoot z q := hζ.of_map_of_injective C₀.subtype_injective
  have hdvd : q ∣ Fintype.card C₀ - 1 := by
    rw [hz.eq_orderOf]
    exact orderOf_dvd_of_pow_eq_one
      (FiniteField.pow_card_sub_one_eq_one z (hz.ne_zero hq.ne_zero))
  rw [hcard] at hdvd
  have hmod : p ^ (e : ℕ) ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ p (Fact.out : p.Prime).pos)).mpr hdvd).symm
  exact ⟨e, e.pos, hmod, entrance_constant_sequence has hcard⟩

private theorem entrance_order_prime_fixes_root {E : Type u} [Field E] [Algebra K E]
    {q : ℕ} (hq : q.Prime) {σ : Gal(E/K)} (hσ : orderOf σ = q)
    {ζ : E} (hζ : IsPrimitiveRoot ζ q) : σ ζ = ζ := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let f := hζ.autToPow K
  have hdq : orderOf (f σ) ∣ q := hσ ▸ orderOf_map_dvd f σ
  have hdq' : orderOf (f σ) ∣ q - 1 := by
    rw [← ZMod.card_units q]
    exact orderOf_dvd_card
  have horder : orderOf (f σ) = 1 := by
    obtain h | h := (Nat.dvd_prime hq).mp hdq
    · exact h
    · exfalso
      rw [h] at hdq'
      exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt) (Nat.sub_lt hq.pos Nat.one_pos)) hdq'
  have hf : f σ = 1 := orderOf_eq_one_iff.mp horder
  rw [← hζ.autToPow_spec K, show hζ.autToPow K σ = f σ from rfl, hf]
  simp [ZMod.val_one]

private theorem entrance_nontrivial_kummer {M E : Type u} [Field M] [Field E] [Algebra M E]
    [FiniteDimensional M E] [IsGalois M E]
    {q : ℕ} (hq : q.Prime) (hM : Module.finrank M E = q)
    {ζ : M} (hζ : IsPrimitiveRoot ζ q) :
    ∃ x : M, x ≠ 0 ∧ kth q x ≠ kth q 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : IsCyclic Gal(E/M) := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank M E).trans hM)
  have hζ' : (primitiveRoots (Module.finrank M E) M).Nonempty := by
    rw [hM]
    exact ⟨ζ, (mem_primitiveRoots hq.pos).mpr hζ⟩
  obtain ⟨α, ⟨a, ha⟩, ha_top⟩ := exists_root_adjoin_eq_top_of_isCyclic M E hζ'
  have hirr : Irreducible (X ^ q - C a) := by
    rw [← hM]
    exact irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm ha_top
  have hnroot (v : M) : v ^ q ≠ a := by
    intro hv
    have hn : IsRoot (X ^ q - C a) v := by simp [IsRoot.def, hv]
    have hdeg := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hirr hn)
    rw [natDegree_X_pow_sub_C a] at hdeg
    exact hq.ne_one hdeg
  refine ⟨a, ?_, ?_⟩
  · intro h
    exact hnroot 0 (by simp [h, hq.ne_zero])
  · intro eq
    obtain ⟨v, _, hv⟩ := kth_eq.mp eq
    exact hnroot v (by simpa using hv.symm)

/-- Over a non-separably-closed field, Artin–Schreier surjectivity in every
finite extension supplies a finite separable extension with a nontrivial
Kummer color and a tower of suitable finite subfields. -/
theorem exists_kummer_tower (hnot : ¬ IsSepClosed K)
    (hasAS : ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E],
      ∀ a : E, ∃ x : E, x ^ p - x = a) :
    ∃ (L : Type u) (hL : Field L), letI := hL
      ∃ (hKL : Algebra K L), letI := hKL
        FiniteDimensional K L ∧ ∃ q : ℕ, Tower L p q ∧
          ∃ x : L, x ≠ 0 ∧ kth q x ≠ kth q 1 := by
  have hf : ∃ f : K[X], f.Separable ∧ ¬ f.Splits := by
    by_contra h
    apply hnot
    exact ⟨fun f hsep => by_contra fun hs => h ⟨f, hsep, hs⟩⟩
  obtain ⟨f, hsep, hns⟩ := hf
  let Ω := AlgebraicClosure K
  let E := adjoin K (f.rootSet Ω)
  let : IsSplittingField K E f := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional K E := IsSplittingField.finiteDimensional E f
  let : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  have hne : Module.finrank K E ≠ 1 := by
    intro he
    obtain ⟨g⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr he
    have hs := (IsSplittingField.splits E f).map g.symm.toRingHom
    rw [Polynomial.map_map] at hs
    have hcomp : g.symm.toRingHom.comp (algebraMap K E) = RingHom.id K := by
      ext x
      exact g.symm.commutes x
    exact hns (by simpa only [hcomp, Polynomial.map_id] using hs)
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpq : p ≠ q := fun he => entrance_not_dvd_galois (E := E) hasAS (he ▸ hdvd)
  have hn : (q : K) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff K p q, Nat.dvd_prime hq]
    exact fun h => h.elim (Fact.out : p.Prime).ne_one hpq
  let : NeZero (q : K) := ⟨hn⟩
  let g : K[X] := X ^ q - 1
  have hg : g.Separable := by
    exact separable_X_pow_sub_C 1 hn one_ne_zero
  let B := adjoin K (g.rootSet Ω)
  let : IsSplittingField K B g := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional K B := IsSplittingField.finiteDimensional B g
  let : IsGalois K B := IsGalois.of_separable_splitting_field hg
  let T := E ⊔ B
  let : FiniteDimensional K T := inferInstance
  let : IsGalois K T := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hqT : q ∣ Module.finrank K T :=
    hdvd.trans (finrank_dvd_of_le_right (le_sup_left : E ≤ T))
  have hqcard : q ∣ Nat.card Gal(T/K) := by
    rwa [IsGalois.card_aut_eq_finrank K T]
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := Gal(T/K)) q hqcard
  let M := fixedField (Subgroup.zpowers σ)
  have hM : Module.finrank M T = q := by
    rw [show M = fixedField (Subgroup.zpowers σ) from rfl,
      finrank_fixedField_eq_card, Nat.card_zpowers, hσ]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) q
  have hζB : ζ ∈ B := by
    apply subset_adjoin K _
    rw [mem_rootSet_of_ne hg.ne_zero]
    simpa [g, sub_eq_zero] using hζ.pow_eq_one
  let z : T := ⟨ζ, (le_sup_right : B ≤ T) hζB⟩
  have hz : IsPrimitiveRoot z q := hζ.of_map_of_injective T.val.injective
  have hzM : z ∈ M :=
    (entrance_mem_fixedField_zpowers_iff σ z).mpr (entrance_order_prime_fixes_root hq hσ hz)
  let zM : M := ⟨z, hzM⟩
  have hzM' : IsPrimitiveRoot zM q := hz.of_map_of_injective M.val.injective
  let : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  exact ⟨M, inferInstance, inferInstance, inferInstance, q,
    entrance_tower_of_root (hasAS M) hq hzM', entrance_nontrivial_kummer hq hM hzM'⟩

end D2
