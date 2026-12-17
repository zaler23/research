import Descent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open scoped BigOperators Classical
noncomputable section

namespace D2

universe u
variable {K : Type u} [Field K]

/-- Finite integral subrings inside finite field extensions are local. -/
def FiniteExtensionLocal (R : Subring K) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E] (S : Subring E),
    (∀ x ∈ R, algebraMap K E x ∈ S) →
    (∃ (n : ℕ) (b : Fin n → E), ∀ z : E, z ∈ S ↔
      ∃ a : Fin n → R, z = ∑ i, algebraMap K E (a i : K) * b i) →
    IsLocalRing S

theorem FiniteExtensionLocal.subalgebra {R : Subring K} (hloc : FiniteExtensionLocal R)
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra R E]
    (hmap : ∀ a : R, algebraMap R E a = algebraMap K E (a : K))
    (A : Subalgebra R E) [Module.Finite R A] : IsLocalRing A := by
  classical
  obtain ⟨s, hs⟩ := (Module.finite_def.mp (inferInstance : Module.Finite R A))
  let b (i : Fin s.card) : A := (s.equivFin.symm i).1
  have hb : Set.range b = (s : Set A) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hz
      exact ⟨s.equivFin ⟨z, hz⟩, by simp [b]⟩
  change IsLocalRing A.toSubring
  apply hloc E A.toSubring
  · intro a ha
    rw [← hmap ⟨a, ha⟩]
    exact A.algebraMap_mem _
  · refine ⟨s.card, fun i => (b i : E), fun x => ?_⟩
    constructor
    · intro hx
      have hx' : (⟨x, hx⟩ : A) ∈ Submodule.span R (Set.range b) := by
        rw [hb, hs]
        exact Submodule.mem_top
      obtain ⟨a, he⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx'
      refine ⟨a, ?_⟩
      have he' := congrArg A.val he.symm
      simpa only [map_sum, map_mul, AlgHom.commutes, Subalgebra.val_apply, Algebra.smul_def, hmap] using he'
    · rintro ⟨a, rfl⟩
      apply A.sum_mem
      intro i _
      rw [← hmap (a i)]
      exact A.mul_mem (A.algebraMap_mem _) (b i).property

end D2
