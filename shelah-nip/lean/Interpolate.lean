import Patterns
import Mathlib.FieldTheory.Finite.Basic
open scoped Classical
open Finset
noncomputable section
namespace D2
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/- After normalization, each fiber of the Artin-Schreier map has at most p points. -/
open Polynomial in
omit [CharP K p] in
theorem as_card (S : Finset K) (b : K) (hb : b ≠ 0) :
    S.card ≤ (S.image fun a => (a/b)^p-a/b).card * p := by
  let g (a : K) := (a/b)^p - a/b
  have sm : Set.MapsTo g (↑S : Set K) (↑(S.image g) : Set K) :=
    fun x hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise sm]
  refine le_trans (sum_le_card_nsmul _ _ p ?_) (by simp [g])
  intro y _
  let f : K[X] := X ^ p - X - C y
  have hp := (Fact.out : p.Prime).one_lt
  have hd : f.natDegree = p := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow_sub_X hp]
    rw [natDegree_X_pow_sub_X hp]
    simpa using (Fact.out : p.Prime).pos
  have hn : f ≠ 0 := fun e => by rw [e,natDegree_zero] at hd; omega
  refine le_trans (card_le_card_of_injOn (fun a => a/b) (t:=f.roots.toFinset) ?_ ?_) ?_
  · intro x hx
    have hxy := (mem_filter.mp hx).2
    rw [mem_coe, Multiset.mem_toFinset, mem_roots hn, IsRoot.def]
    simp only [f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact hxy
  · intro x _ z _ h
    exact (div_left_inj₀ hb).mp h
  · exact f.roots.toFinset_card_le.trans ((card_roots' f).trans_eq hd)

def ASim (p : ℕ) [Fact p.Prime] [CharP K p] (J : AddSubgroup K) : AddSubgroup K :=
  J.map ((frobenius K p).toAddMonoidHom - AddMonoidHom.id K)

variable {J : AddSubgroup K} {F : Subfield K}

theorem mem_ASim {x : K} : x ∈ ASim p J ↔ ∃ y ∈ J, y^p-y=x := Iff.rfl

theorem as_one {x : K} (hx : x ∈ J) : x^p-x ∈ ASim p J :=
  mem_ASim.mpr ⟨x,hx,rfl⟩

theorem as_iter (closed : ∀ x ∈ J, x^p ∈ J) {x : K} (hx : x ∈ J) (n : ℕ) :
    x^(p^n) ∈ J ∧ x^(p^n) - x ∈ ASim p J := by
  induction n with
  | zero => simp [hx]
  | succ n h =>
    rw [pow_succ,pow_mul]
    exact ⟨closed _ h.1, by
      simpa using (ASim p J).add_mem (as_one h.1) h.2⟩


/-- A single elimination step preserves the entire Artin-Schreier quotient; c and u need not be independent. -/
theorem as_step (closed : ∀ x ∈ J, x^p ∈ J)
    (smul : ∀ t ∈ F, ∀ x ∈ J, t*x ∈ J) {z c u v : K} (n : ℕ)
    (hz : z ∈ F) (hc : c ∈ J) (hu : u ∈ J)
    (h : (z^p-z)^(p^n)*u - (v-z*c) ∈ ASim p J) :
    z^(p^(n+1)) * (c^(p^(n+1)) + u - u^p) - v ∈ ASim p J := by
  have h1 := (as_iter closed (smul z hz c hc) (n+1)).2
  have h2 := as_one (p:=p) (smul _ (F.pow_mem hz (p^n)) u hu)
  have h3 := (ASim p J).add_mem ((ASim p J).sub_mem h1 h2) h
  convert h3 using 1
  rw [mul_pow z c, mul_pow, sub_pow_char_pow, pow_succ, pow_mul, pow_mul,
    ← pow_mul z p (p^n), Nat.mul_comm p (p^n), pow_mul]
  ring

/-- Given enough scalars, one can simultaneously prescribe arbitrary values of n tests in J / (Frob - 1)J.
Sample points are fixed before choosing targets. -/
theorem as_interpolate (closed : ∀ x ∈ J, x^p ∈ J)
    (smul : ∀ t ∈ F, ∀ x ∈ J, t*x ∈ J) (n : ℕ) (S : Finset K)
    (hSF : ∀ a ∈ S, a ∈ F) (hs : p^n < S.card) :
    ∃ a : Fin n → K, (∀ i, a i ∈ S) ∧
      ∀ v : Fin n → K, (∀ i, v i ∈ J) → ∃ x ∈ J,
      ∀ i, (a i)^(p^n)*x - v i ∈ ASim p J := by
  induction n generalizing S with
  | zero =>
    exact ⟨Fin.elim0,(fun i => Fin.elim0 i),fun _ _ => ⟨0,J.zero_mem,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    have hp := (Fact.out : p.Prime).pos
    obtain ⟨b,hb,hbz⟩ := exists_mem_ne ((Nat.one_le_pow _ _ hp).trans_lt hs) (0:K)
    let g (w : K) := (w/b)^p - w/b
    let T := S.image g
    have ht : p^n < T.card := by
      have h := hs.trans_le (as_card (p:=p) S b hbz)
      rw [pow_succ] at h
      exact (Nat.mul_lt_mul_right hp).mp h
    have tf : ∀ x ∈ T, x ∈ F := by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      exact F.sub_mem (F.pow_mem (F.div_mem (hSF w hw) (hSF b hb)) _)
        (F.div_mem (hSF w hw) (hSF b hb))
    obtain ⟨a,ha,hr⟩ := ih T tf ht
    choose w hw hwa using fun i => mem_image.mp (ha i)
    let B : Fin (n+1) → K := Fin.cons b w
    have hB (i : Fin (n+1)) : B i ∈ S := by
      cases i using Fin.cases
      · exact hb
      · exact hw _
    refine ⟨B,hB,?_⟩
    intro v hv
    let z (i : Fin (n+1)) := B i / b
    have hz (i : Fin (n+1)) : z i ∈ F := F.div_mem (hSF _ (hB i)) (hSF _ hb)
    let V (i : Fin n) := v i.succ - z i.succ * v 0
    have hV i : V i ∈ J := J.sub_mem (hv _) (smul _ (hz _) _ (hv _))
    obtain ⟨u,hu,gu⟩ := hr V hV
    let t := (v 0)^(p^(n+1)) + u - u^p
    have htj : t ∈ J := J.sub_mem (J.add_mem (as_iter closed (hv 0) (n+1)).1 hu)
      (closed _ hu)
    refine ⟨(b^(p^(n+1)))⁻¹*t,smul _ (F.inv_mem (F.pow_mem (hSF b hb) _)) t htj,?_⟩
    intro i
    have he : (B i)^(p^(n+1)) * ((b^(p^(n+1)))⁻¹*t) = z i ^(p^(n+1))*t := by
      unfold z
      rw [div_pow, div_eq_mul_inv, mul_assoc]
    rw [he]
    apply as_step closed smul n (hz i) (hv 0) hu
    cases i using Fin.cases with
    | zero =>
      have ez : z 0 = 1 := div_self hbz
      simp [ez, ne_of_gt hp]
    | succ j =>
      have ej : (z j.succ)^p-z j.succ = a j := by
        simpa only [z,B,Fin.cons_succ,g] using hwa j
      rw [ej]
      exact gu j

end D2
