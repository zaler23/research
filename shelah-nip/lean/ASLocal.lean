import Interpolate
import Mathlib.Algebra.CharP.Subring
open FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
namespace D2
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Additive subgroup of a principal ideal in R. -/
def principal (R : Subring K) (d : K) : AddSubgroup K :=
  R.toAddSubgroup.map (AddMonoidHom.mulLeft d)

theorem mem_principal {R : Subring K} {d x : K} :
    x ∈ principal R d ↔ ∃ y ∈ R, d*y=x := Iff.rfl

theorem principal_mul {R : Subring K} {d a y : K}
    (ha : a ∈ R) (hy : y ∈ principal R d) : a*y ∈ principal R d := by
  obtain ⟨u,hu,rfl⟩ := mem_principal.mp hy
  exact mem_principal.mpr ⟨a*u,R.mul_mem ha hu, by ring⟩

theorem principal_power {R : Subring K} {d : K} (hd : d ∈ R)
    (l : ℕ) (hl : 0 < l) (x : K) (hx : x ∈ principal R d) : x^l ∈ principal R d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hy : x ∈ R := by
    obtain ⟨y,hy,rfl⟩ := mem_principal.mp hx
    exact R.mul_mem hd hy
  rw [pow_succ]
  exact principal_mul (R.pow_mem hy _) hx

/-- R is not required to contain all of K, only arbitrarily large finite subfields or an infinite subfield. -/
def Rich (R : Subring K) : Prop :=
  ∀ N : ℕ, ∃ (F : Subfield K) (S : Finset K), (F:Set K) ⊆ R ∧
      (∀ a ∈ S, a ∈ F) ∧ N < S.card

theorem principal_definable {R : Subring K}
    (hr : (Set.univ : Set K).Definable₁ ring (R : Set K)) (d : K) :
    (Set.univ : Set K).Definable ring
      {v : (Fin 1 ⊕ Fin 1) → K | v (.inr 0) * v (.inl 0) ∈ ASim p (principal R d)} := by
  let I := (Fin 1 ⊕ Fin 1) ⊕ Fin 1
  let f (w : I → K) := d * w (.inr 0)
  have hf : (Set.univ : Set K).TermDefinable ring f :=
    ring_term_mul (ring_term_const (Set.mem_univ _)) (ring_term_var _)
  have hx : (Set.univ : Set K).Definable ring {w : I → K | w (.inr 0) ∈ R} :=
    Set.Definable.preimage_comp (fun _ : Fin 1 => (Sum.inr 0 : I)) hr
  have he : (Set.univ : Set K).Definable ring {w : I → K |
      (f w)^p - f w = w (.inl (.inr 0))*w (.inl (.inl 0))} :=
    ring_eq_definable (ring_term_sub (ring_term_pow hf _) hf)
      (ring_term_mul (ring_term_var _) (ring_term_var _))
  convert (hx.inter he).exists_of_finite using 1
  ext v
  rw [Set.mem_ofPred_eq,mem_ASim]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨y,hy,rfl⟩ := mem_principal.mp hu
    exact ⟨fun _ => y,hy,h⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨d * u 0,mem_principal.mpr ⟨u 0,hu,rfl⟩,h⟩

def ASBound (R : Subring K) (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ d : K, ∃ n : ℕ, ¬ ∃ (t : Fin n → K) (x : Set (Fin n) → K),
    ∀ s i, t i * x s ∈ ASim p (principal R d) ↔ i ∈ s

theorem RingNIP.as_bound (h : RingNIP K) {R : Subring K}
    (hr : (Set.univ : Set K).Definable₁ ring (R : Set K)) : ASBound R p := by
  intro d
  obtain ⟨n,_,hn⟩ := h (Fin 1) (Fin 1) _ (principal_definable (p:=p) hr d)
  refine ⟨n,?_⟩
  rintro ⟨t,x,ht⟩
  exact hn ⟨fun i _ => t i, fun s _ => x s, ht⟩

/-- Key application: every element in a definable principal ideal has an Artin-Schreier preimage in the same principal ideal. -/
theorem as_onto_of_pattern {R : Subring K}
    (hno : ASBound R p) (hf : Rich R)
    {d : K} (hd : d ∈ R) {y : K} (hy : y ∈ principal R d) :
    y ∈ ASim p (principal R d) := by
  by_contra hbad
  obtain ⟨n,hn⟩ := hno d
  obtain ⟨F,S,le,hSF,hs⟩ := hf (p^n)
  let J := principal R d
  have hc := principal_power hd p (Fact.out : p.Prime).pos
  obtain ⟨a,_,ga⟩ := as_interpolate (F:=F) hc (fun _ ha _ => principal_mul (le ha))
    n S hSF hs
  let v (s : Set (Fin n)) (i : Fin n) := if i ∈ s then (0:K) else y
  have hv (s : Set (Fin n)) (i : Fin n) : v s i ∈ J := by
    unfold v; split
    · exact J.zero_mem
    · exact hy
  choose x _ hx using fun s => ga (v s) (hv s)
  apply hn
  refine ⟨fun i => a i^(p^n), x, ?_⟩
  intro s i
  change a i ^ (p^n) * x s ∈ ASim p J ↔ i ∈ s
  have hi := hx s i
  by_cases he : i ∈ s
  · exact iff_of_true (by simpa [v,he] using hi) he
  · refine iff_of_false (fun hc' => hbad ?_) he
    simpa [v, he] using (ASim p J).sub_mem hc' hi

/-- Key application: every element in a definable principal ideal has an Artin-Schreier preimage in the same principal ideal. -/
theorem as_onto_ideal (h : RingNIP K) {R : Subring K}
    (hr : (Set.univ : Set K).Definable₁ ring (R : Set K)) (hf : Rich R)
    {d : K} (hd : d ∈ R) {y : K} (hy : y ∈ principal R d) :
    y ∈ ASim p (principal R d) :=
  as_onto_of_pattern (h.as_bound hr) hf hd hy

/-- KSW Artin-Schreier surjectivity is the full-field special case of the preceding theorem. -/
theorem as_surjective [Infinite K] (h : RingNIP K) (a : K) : ∃ u : K, u^p-u = a := by
  have ht : Rich (⊤ : Subring K) := by
    intro N
    obtain ⟨S,hs⟩ := Infinite.exists_subset_card_eq K (N+1)
    exact ⟨⊤, S, fun _ _ => trivial,fun _ _ => trivial, by omega⟩
  have hdef : (Set.univ:Set K).Definable₁ ring ((⊤ : Subring K) : Set K) :=
    Set.definable_univ
  have ha : a ∈ principal (⊤ : Subring K) 1 := mem_principal.mpr ⟨a,trivial,one_mul a⟩
  obtain ⟨u,_,hu⟩ := mem_ASim.mp (as_onto_ideal (p:=p) h hdef ht (one_mem _) ha)
  exact ⟨u,hu⟩


omit [CharP K p] in
theorem as_difference {R : Subring K} {x : K} (hx : x ∈ R) :
    x^p - x ∈ principal R (x*(1-x)) := by
  have hp := (Fact.out : p.Prime).pos
  let s := ∑ i ∈ Finset.range (p-1), x^i
  refine mem_principal.mpr ⟨-s,R.neg_mem (R.sum_mem fun i _ => R.pow_mem hx i),?_⟩
  calc
    _ = x*((x-1)*s) := by ring
    _ = x * (x^(p-1) - 1) := by rw [show (x-1)*s = _ from mul_geom_sum x (p-1)]
    _ = _ := by rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hp, mul_one]

/- Locality uses only the single principal ideal x(1-x)R. -/
theorem as_local_of_pattern {R : Subring K}
    (hno : ASBound R p) (hf : Rich R) :
    IsLocalRing R := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  have hp := (Fact.out : p.Prime).pos
  have hp' := (Fact.out : p.Prime).one_lt
  have hd := R.mul_mem x.property (R.sub_mem R.one_mem x.property)
  obtain ⟨z,hz,he⟩ := mem_ASim.mp
    (as_onto_of_pattern hno hf hd (as_difference (p:=p) x.property))
  obtain ⟨u,hu,rfl⟩ := mem_principal.mp hz
  let v : R := ⟨u,hu⟩
  let t := x - x*(1-x)*v
  have ht : t^p=t := by
    apply R.subtype_injective
    rw [map_pow]
    change ((x:K) - (x:K)*(1-(x:K))*u)^p = (x:K) - (x:K)*(1-(x:K))*u
    rw [sub_pow_char]
    linear_combination -he
  by_cases hzero : t=0
  · right
    by_cases hx : x=0
    · simp [hx]
    apply IsUnit.of_mul_eq_one v
    apply mul_left_cancel₀ hx
    rw [← mul_assoc, mul_one]
    exact (sub_eq_zero.mp hzero).symm
  · left
    have hpow : t^(p-1) = 1 := by
      apply mul_right_cancel₀ hzero
      rw [← pow_succ, Nat.sub_add_cancel hp, ht,one_mul]
    have hu' : IsUnit t := (isUnit_pow_iff (n:=p-1) (by omega)).mp (by rw [hpow]; simp)
    have hprod : t = x*(1-(1-x)*v) := by unfold t; ring
    rw [hprod] at hu'
    exact isUnit_of_mul_isUnit_left hu'

/- Locality uses only the single principal ideal x(1-x)R. -/
include p in
theorem as_local (h : RingNIP K) {R : Subring K}
    (hr : (Set.univ : Set K).Definable₁ ring (R : Set K)) (hf : Rich R) :
    IsLocalRing R :=
  as_local_of_pattern (h.as_bound (p:=p) hr) hf

end D2
#print axioms D2.as_surjective
#print axioms D2.as_local
