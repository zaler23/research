import HenselSplit
import HenselNormal
import Mathlib.FieldTheory.SplittingField.Construction

open Polynomial IsLocalRing
noncomputable section

namespace D2

universe u
variable {K : Type u} [Field K]

/-- 若有限扩张中由有界个整元素生成的代数为局部环，则这个赋值子环满足
    简单剩余根提升。 -/
theorem henselian_of_finite_extension_local (R : Subring K)
    (hv : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) (hloc : FiniteExtensionLocal R) :
    HenselianLocalRing R := by
  classical
  let V := ValuationSubring.ofSubring R hv
  let : IsLocalRing R := inferInstanceAs (IsLocalRing V)
  refine { is_henselian := ?_ }
  intro f hf a ha hder
  let p : K[X] := f.map R.subtype
  let E := p.SplittingField
  have hm (r : R) : algebraMap R E r = algebraMap K E (r : K) := rfl
  have hsE : (f.map (algebraMap R E)).Splits := by
    rw [IsScalarTower.algebraMap_eq R K E, ← map_map]
    exact SplittingField.splits p
  let A := Algebra.adjoin R (f.rootSet E)
  let : Module.Finite R A := Algebra.finite_adjoin_of_finite_of_isIntegral
    (f.rootSet_finite E) (fun r hr => ⟨f, hf, hf.mem_rootSet.mp hr⟩)
  let : IsLocalRing A := hloc.subalgebra hm A
  have hinj : Function.Injective (algebraMap R A) := by
    intro r s he
    have he' := congrArg A.val he
    simp only [AlgHom.commutes, hm] at he'
    exact Subtype.ext ((algebraMap K E).injective he')
  let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hinj
  let fA : A[X] := f.map (algebraMap R A)
  let aA : A := algebraMap R A a
  have fAhm : fA.Monic := hf.map _
  have fAsplit : fA.Splits := by
    have hmap : fA.map (algebraMap A E) = f.map (algebraMap R E) := by
      rw [show fA = f.map (algebraMap R A) from rfl, map_map,
        ← IsScalarTower.algebraMap_eq R A E]
    apply Splits.of_splits_map_of_injective (i := algebraMap A E)
      (FaithfulSMul.algebraMap_injective A E) (hmap.symm ▸ hsE)
    intro r hr
    rw [hmap] at hr
    have hmem : r ∈ f.rootSet E := by
      simpa only [rootSet_def, aroots_def, Finset.mem_coe, Multiset.mem_toFinset] using hr
    exact ⟨⟨r, Algebra.subset_adjoin hmem⟩, rfl⟩
  have haA : fA.eval aA ∈ maximalIdeal A := by
    change ((f.map (algebraMap R A)).eval (algebraMap R A a)) ∈ maximalIdeal A
    rw [eval_map_apply, mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => ((mem_maximalIdeal (f.eval a)).mp ha) ((isUnit_map_iff (algebraMap R A) _).mp h)
  have hdA : IsUnit (fA.derivative.eval aA) := by
    change IsUnit ((f.map (algebraMap R A)).derivative.eval (algebraMap R A a))
    rw [derivative_map, eval_map_apply]
    exact hder.map (algebraMap R A)
  obtain ⟨b, hfb, hba, hbd⟩ := lift_in_local_split fAhm fAsplit aA haA hdA
  have hstab (σ : E ≃ₐ[K] E) (z : E) (hz : z ∈ A) : σ z ∈ A := by
    have hbelow : A ≤ A.comap (σ.restrictScalars R).toAlgHom := by
      apply Algebra.adjoin_le
      intro x hx
      apply Algebra.subset_adjoin
      apply hf.mem_rootSet.mpr
      change aeval ((σ.restrictScalars R).toAlgHom x) f = 0
      rw [aeval_algHom_apply, hf.mem_rootSet.mp hx, map_zero]
    exact hbelow hz
  let act (σ : E ≃ₐ[K] E) : A →ₐ[R] A :=
    ((σ.restrictScalars R).toAlgHom.comp A.val).codRestrict A (fun z => hstab σ z z.2)
  have act_cancel (σ : E ≃ₐ[K] E) (z : A) : act σ.symm (act σ z) = z :=
    Subtype.ext (σ.symm_apply_apply _)
  have hfixed (σ : E ≃ₐ[K] E) : σ (b : E) = (b : E) := by
    have hsa : act σ aA = aA := (act σ).commutes a
    have hsba : act σ b - aA ∈ maximalIdeal A := by
      rw [← hsa, ← map_sub, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hback := hu.map (act σ.symm).toRingHom
      exact ((mem_maximalIdeal (b - aA)).mp hba) (by
        change IsUnit (act σ.symm (act σ (b - aA))) at hback
        rwa [act_cancel] at hback)
    have hdiff : b - act σ b ∈ maximalIdeal A := by
      convert (maximalIdeal A).sub_mem hba hsba using 1
      ring
    have hsroot : fA.eval (act σ b) = 0 := by
      change ((f.map (algebraMap R A)).eval (act σ b)) = 0
      rw [eval_map_algebraMap, aeval_algHom_apply, ← eval_map_algebraMap]
      change act σ (fA.eval b) = 0
      rw [hfb, map_zero]
    have hfix : b = act σ b :=
      IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hfb hsroot
        ((mem_maximalIdeal (b - act σ b)).mp hdiff) hbd
    exact congrArg A.val hfix.symm
  have hfbE : aeval (b : E) f = 0 := by
    rw [show (b : E) = A.val b from rfl, aeval_algHom_apply, ← eval_map_algebraMap]
    change A.val (fA.eval b) = 0
    rw [hfb, map_zero]
  have hdbE : aeval (b : E) f.derivative ≠ 0 := by
    rw [show (b : E) = A.val b from rfl, aeval_algHom_apply, ← eval_map_algebraMap,
      ← derivative_map]
    intro he
    apply hbd.ne_zero
    exact Subtype.val_injective (he.trans (map_zero A.val).symm)
  have heval (g : R[X]) : aeval (b : E) (g.map R.subtype) = aeval (b : E) g :=
    (aeval_eq_aeval_map rfl g (b : E)).symm
  have hrootK : aeval (b : E) p = 0 := (heval f).trans hfbE
  have hsimpleK : aeval (b : E) p.derivative ≠ 0 := by
    change aeval (b : E) (f.map R.subtype).derivative ≠ 0
    rwa [derivative_map, heval]
  obtain ⟨bK, hbK⟩ := mem_base_of_fixed_simple_root p (b : E) hrootK hsimpleK hfixed
  have hbintE : IsIntegral R (b : E) := ⟨f, hf, hfbE⟩
  have hbintK : IsIntegral R bK := isIntegral_algebraMap_iff.mp (hbK.symm ▸ hbintE)
  have hbintV : IsIntegral V bK := hbintK
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hbintV
  have hmem : bK ∈ R := by
    rw [← hw]
    exact w.property
  let bR : R := ⟨bK, hmem⟩
  have hbA : algebraMap R A bR = b := Subtype.ext (by
    change algebraMap R E bR = (b : E)
    exact hbK)
  refine ⟨bR, ?_, ?_⟩
  · have he := eval_map_apply (p := f) (algebraMap R A) bR
    rw [hbA] at he
    change fA.eval b = algebraMap R A (f.eval bR) at he
    exact hinj (he.symm.trans (hfb.trans (map_zero _).symm))
  · rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hU
    have hU' := hU.map (algebraMap R A)
    rw [map_sub, hbA] at hU'
    exact ((mem_maximalIdeal (b - aA)).mp hba) hU'

end D2
