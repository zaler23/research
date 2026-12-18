import Combine
import TraceAlgebra
open scoped Pointwise Classical
open Submodule Finset
noncomputable section
namespace D2
variable {L : Type*} [Field L] {p q : ℕ}

/-- Only a constant-field tower with degrees growing by factors of p is needed; perfection of L is not assumed. -/
def Tower (L : Type*) [Field L] (p q : ℕ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ p^e ≡ 1 [MOD q] ∧
    ∀ r : ℕ, ∃ (C : Subfield L) (_ : Fintype C), Fintype.card C = p^(e*p^r)

/-- Given all finite constant subfields (as in KSW), Fermat's little theorem directly supplies the tower. -/
theorem tower_of_constants (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h : ∀ m : ℕ, 0 < m → ∃ (C : Subfield L) (_ : Fintype C), Fintype.card C = p^m) :
    Tower L p q := by
  have h1 : 0 < q-1 := Nat.sub_pos_of_lt hq.one_lt
  exact ⟨q-1,h1,Nat.ModEq.pow_card_sub_one_eq_one hq ((Nat.coprime_primes hp hq).mpr hne),
    fun r => h _ (Nat.mul_pos h1 (pow_pos hp.pos r))⟩

theorem nest (C D : Subfield L) [Fintype C] [Fintype D]
    {m : ℕ} (he : Fintype.card D = Fintype.card C ^ m) : C ≤ D := by
  intro x hx
  apply (sub_mem_iff_pow D x).mpr
  rw [he]
  have h := congrArg (fun z : C => (z : L)) (FiniteField.pow_card_pow m (⟨x,hx⟩ : C))
  simpa using h

theorem Tower.extract (h : Tower L p q) (hp : p.Prime) (n : ℕ) :
    ∃ (m : ℕ) (C D : Subfield L) (_ : Fintype C) (_ : Fintype D),
      n ≤ m ∧ (∃ l : ℕ, p^m = 1+q*l) ∧ Fintype.card C = p^m ∧
      Fintype.card D = p^(p*m) ∧ C ≤ D ∧
      ∀ N : ℕ, ∃ (F : Subfield L) (_ : Fintype F), D ≤ F ∧ N ≤ Fintype.card F := by
  obtain ⟨e,he,hq,ht⟩ := h
  let m := e*p^n
  have hm : n ≤ m :=
    (Nat.lt_two_pow_self (n:=n)).le.trans
      ((Nat.pow_le_pow_left hp.two_le n).trans (Nat.le_mul_of_pos_left _ he))
  have hm0 : 0 < m := Nat.mul_pos he (pow_pos hp.pos n)
  have hmod : 1 ≡ p^m [MOD q] := by
    rw [show m = e*p^n from rfl, pow_mul]
    simpa only [one_pow] using Nat.ModEq.pow (p^n) hq.symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow m p hp.pos)).mp hmod
  have h1 := Nat.one_le_pow m p hp.pos
  obtain ⟨C, IC, hC⟩ := ht n
  obtain ⟨D, ID, hD⟩ := ht (n+1)
  let _ : Fintype C := IC
  let _ : Fintype D := ID
  have hDC : Fintype.card D = p^(p*m) := by
    rw [hD, pow_succ]; unfold m; ring
  have hle : C ≤ D := by
    apply nest C D (m:=p)
    rw [hDC, hC, ← pow_mul, Nat.mul_comm p m]
  refine ⟨m,C,D,IC,ID,hm,⟨j, by omega⟩,hC,hDC,hle,?_⟩
  intro N
  obtain ⟨F, IF, hF⟩ := ht ((n+1)+N)
  let _ : Fintype F := IF
  have hFD : Fintype.card F = Fintype.card D ^ (p^N) := by
    rw [hF,hD,pow_add,← pow_mul, Nat.mul_assoc]
  refine ⟨F,IF,nest D F hFD,?_⟩
  rw [hFD]
  have hmin : 2 ≤ Fintype.card D := Fintype.one_lt_card
  have hb (l : ℕ) := (Nat.lt_two_pow_self (n:=l)).le
  exact (hb N).trans ((Nat.pow_le_pow_left hp.two_le N).trans
    ((hb (p^N)).trans (Nat.pow_le_pow_left hmin _)))

end D2
