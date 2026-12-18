import Combine
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section

namespace D2

variable {K L : Type*} [Field K] [Field L]

private theorem unit_value_mem_inverse (R : Subring K) (a : R) (ha : IsUnit a) :
    (a : K) ≠ 0 ∧ (a : K)⁻¹ ∈ R := by
  obtain ⟨u, rfl⟩ := ha
  let v := Units.map R.subtype.toMonoidHom u
  refine ⟨v.ne_zero, ?_⟩
  change (v : K)⁻¹ ∈ R
  rw [← Units.val_inv_eq_inv_val]
  exact (↑u⁻¹ : R).property

/-- In a local ring, if two elements sum to 1 then at least one is a unit in the ring. -/
theorem local_test_of_isLocalRing (R : Subring K) [IsLocalRing R] : LocalTest R := by
  intro a b ha hb hab
  let ra : R := ⟨a, ha⟩
  let rb : R := ⟨b, hb⟩
  have hsum : ra + rb = 1 := Subtype.ext hab
  have heq : 1 - ra = rb := sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hsum.symm)
  have hu := IsLocalRing.isUnit_or_isUnit_one_sub_self ra
  rw [heq] at hu
  exact hu.imp (unit_value_mem_inverse R ra) (unit_value_mem_inverse R rb)

theorem valuation_ring_of_mem_or_inv_mem (R : Subring K)
    (h : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) : ValuationRing R :=
  inferInstanceAs (ValuationRing (ValuationSubring.ofSubring R h))

variable [Algebra K L]

/-- The valuation dichotomy restricts directly along the field embedding. -/
theorem restrict_mem_or_inv_mem (R : Subring L) (h : ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) :
    ∀ x : K, x ∈ R.comap (algebraMap K L) ∨ x⁻¹ ∈ R.comap (algebraMap K L) := by
  intro x
  simpa only [Subring.mem_comap, map_inv₀] using h (algebraMap K L x)

/-- Restricting a proper valuation ring to an algebraic subfield remains proper; for finite extensions this follows directly from integral closure. -/
theorem proper_restrict [FiniteDimensional K L] (R : Subring L) (hR : R ≠ ⊤)
    (h : ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) : R.comap (algebraMap K L) ≠ ⊤ := by
  intro htop
  let V := ValuationSubring.ofSubring R h
  have hrange (x : K) : algebraMap K L x ∈ V := by
    change x ∈ R.comap (algebraMap K L)
    rw [htop]
    exact Subring.mem_top x
  let e : K →+* V := (algebraMap K L).codRestrict V.toSubring hrange
  let : Algebra K V := e.toAlgebra
  let : IsScalarTower K V L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply hR
  apply top_unique
  intro x _
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hv : IsIntegral V x := hx.tower_top
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hv
  rw [← hu]
  exact u.property

/-- Package the restricted subring directly as a Mathlib ValuationSubring. -/
def restrictedValuationSubring (R : Subring L) (h : ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) :
    ValuationSubring K :=
  (ValuationSubring.ofSubring R h).comap (algebraMap K L)

@[simp] theorem restrictedValuationSubring_toSubring (R : Subring L)
    (h : ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) :
    (restrictedValuationSubring (K := K) R h).toSubring = R.comap (algebraMap K L) := rfl

theorem restrictedValuationSubring_nontrivial [FiniteDimensional K L] (R : Subring L)
    (hR : R ≠ ⊤) (h : ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) :
    (restrictedValuationSubring (K := K) R h).valuation.IsNontrivial := by
  by_contra hn
  have htop : restrictedValuationSubring (K := K) R h = ⊤ :=
    (ValuationSubring.eq_top_iff _).2 hn
  exact proper_restrict R hR h (congrArg ValuationSubring.toSubring htop)

end D2
