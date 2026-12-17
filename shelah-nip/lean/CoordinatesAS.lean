import ASLocal
import Transfer

/-! An algebra finite over R can be interpreted in K, even though no definition
of the image of K in the pure larger field is assumed. -/
open FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
namespace D2
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
variable {K E : Type*} [Field K] [Field E] [Algebra K E] {d : ℕ}
    {b : Module.Basis (Fin d) K E} {I : Type*}

namespace Coordinates

theorem TD.pow {f : (I → K) → E} (h : TD b f) (i : ℕ) :
    TD b (fun w => (f w)^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact TD.const _
  | succ i ih => simp only [pow_succ]; exact ih.mul h

theorem TD.algebraVar (j : I) : TD b (fun w : I → K => algebraMap K E (w j)) := by
  intro k
  have he (x : K) : b.repr (algebraMap K E x) k = x * b.repr (1:E) k := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply,smul_eq_mul]
  simp only [he]
  exact ring_term_mul (ring_term_var _) (ring_term_const (Set.mem_univ _))

theorem TD.linear {n : ℕ} (j : Fin n → I) (c : Fin n → E) (s : Finset (Fin n)) :
    TD b (fun w : I → K => ∑ i ∈ s, algebraMap K E (w (j i)) * c i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact TD.const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((TD.algebraVar _).mul (TD.const _)).add ih
end Coordinates

open Coordinates

variable {p : ℕ} [Fact p.Prime] [CharP E p]

theorem algebra_AS_definable {R : Subring K} {S : Subring E}
    (hr : (Set.univ : Set K).Definable₁ ring (R : Set K))
    {n : ℕ} (c : Fin n → E) (hs : ∀ z : E, z ∈ S ↔
      ∃ a : Fin n → R, z = ∑ i, algebraMap K E (a i : K) * c i)
    (b : Module.Basis (Fin d) K E) (t : E) :
    (Set.univ : Set K).Definable ring {v : (Fin d ⊕ Fin d) → K |
      read b (v ∘ Sum.inr) * read b (v ∘ Sum.inl) ∈ ASim p (principal S t)} := by
  let J := (Fin d ⊕ Fin d) ⊕ Fin n
  let f (w : J → K) := t * ∑ i, algebraMap K E (w (.inr i)) * c i
  have hf : TD b f := (TD.const t).mul (TD.linear Sum.inr c Finset.univ)
  have hx : (Set.univ : Set K).Definable ring {w : J → K | ∀ i, w (.inr i) ∈ R} := by
    have heq : {w : J → K | ∀ i, w (.inr i) ∈ R} =
        ⋂ i : Fin n, {w : J → K | w (.inr i) ∈ R} := by ext; simp
    rw [heq]
    exact Set.definable_iInter_of_finite fun i =>
      Set.Definable.preimage_comp (fun _ : Fin 1 => (Sum.inr i : J)) hr
  have he : (Set.univ : Set K).Definable ring {w : J → K |
      (f w)^p - f w = read b (w ∘ (Sum.inl ∘ Sum.inr)) * read b (w ∘ (Sum.inl ∘ Sum.inl))} := by
    simp only [sub_eq_add_neg]
    exact ((hf.pow p).add hf.neg).eq ((read_td _).mul (read_td _))
  convert (hx.inter he).exists_of_finite using 1
  ext v
  rw [Set.mem_ofPred_eq,mem_ASim]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_principal.mp hu
    obtain ⟨a,rfl⟩ := (hs _).mp hz
    exact ⟨fun i => (a i : K),fun i => (a i).property,h⟩
  · rintro ⟨u,hu,h⟩
    let a : Fin n → R := fun i => ⟨u i,hu i⟩
    have hmem := (hs _).mpr ⟨a,rfl⟩
    exact ⟨_,mem_principal.mpr ⟨_,hmem,rfl⟩,h⟩

theorem algebra_as_bound [FiniteDimensional K E] (h : RingNIP K)
    {R : Subring K} {S : Subring E}
    (hr : (Set.univ : Set K).Definable₁ ring (R : Set K))
    {n : ℕ} (c : Fin n → E) (hs : ∀ z : E, z ∈ S ↔
      ∃ a : Fin n → R, z = ∑ i, algebraMap K E (a i : K) * c i) :
    ASBound S p := by
  intro t
  let d := Module.finrank K E
  let b : Module.Basis (Fin d) K E := Module.finBasis K E
  obtain ⟨m,_,hm⟩ := h (Fin d) (Fin d) _ (algebra_AS_definable (p:=p) hr c hs b t)
  refine ⟨m,?_⟩
  rintro ⟨y,u,hp⟩
  apply hm
  refine ⟨fun i => b.equivFun (y i), fun s => b.equivFun (u s), fun s i => ?_⟩
  change b.equivFun.symm (b.equivFun (y i)) * b.equivFun.symm (b.equivFun (u s)) ∈
    ASim p (principal S t) ↔ i ∈ s
  rw [b.equivFun.symm_apply_apply,b.equivFun.symm_apply_apply]
  exact hp s i
end D2
#print axioms D2.algebra_as_bound

