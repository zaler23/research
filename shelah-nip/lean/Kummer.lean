import Majority
import Mathlib.Tactic.FieldSimp
open scoped Classical
noncomputable section
namespace D2
variable {L : Type*} [Field L]

/-- Multiplicative q-th power cosets, with zero in its own class. -/
def kth (q : ℕ) (x : L) : Set L := {y | ∃ t : L, t ≠ 0 ∧ y = x*t^q}

def TraceTest (p q : ℕ) (a B b z : L) : Prop :=
  ∃ u : L, u^p-u = a*z ∧ kth q (B-u) = kth q (b-u)

def NoTrace (L : Type*) [Field L] (p q n : ℕ) : Prop :=
  ¬ ∃ (z : Fin n → L) (a B b : Set (Fin n) → L),
     ∀ (S : Set (Fin n)) (i : Fin n), TraceTest p q (a S) (B S) (b S) (z i) ↔ i ∈ S

def Hit (q : ℕ) (D : Finset L) : Prop :=
  ∀ b : L, b ∉ D → ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ kth q (b-u) = kth q (b-v)

theorem kth_eq {x y : L} {q : ℕ} :
    kth q x = kth q y ↔ ∃ t : L, t ≠ 0 ∧ x = y*t^q := by
  constructor
  · intro e
    have h : x ∈ kth q x := ⟨1,one_ne_zero, by simp⟩
    rw [e] at h
    exact h
  · rintro ⟨t,ht,rfl⟩
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨t*a,mul_ne_zero ht ha,by rw [mul_pow,mul_assoc]⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨t⁻¹*a,mul_ne_zero (inv_ne_zero ht) ha,by
        rw [mul_pow,inv_pow,← mul_assoc,mul_inv_cancel_right₀ (pow_ne_zero _ ht)]⟩

theorem kth_law (q : ℕ) : ColourLaw (kth (L:=L) q) := by
  constructor
  · intro x a b e
    obtain ⟨t,ht,he⟩ := kth_eq.mp e
    exact kth_eq.mpr ⟨t, ht, by rw [he,mul_assoc]⟩
  · intro x a ha e
    obtain ⟨t,ht,he⟩ := kth_eq.mp e
    exact kth_eq.mpr ⟨t,ht,by rw [one_mul]; exact mul_right_cancel₀ ha (he.trans (mul_comm _ _))⟩

theorem kth_scale (q : ℕ) (s : L) (hs : s ≠ 0) (a b : L) :
    kth q (s*a) = kth q (s*b) ↔ kth q a = kth q b := by
  refine ⟨fun e => ?_, (kth_law q).scale s a b⟩
  simpa only [inv_mul_cancel_left₀ hs] using (kth_law q).scale s⁻¹ _ _ e

theorem kth_exp {q m : ℕ} (e : ∃ k : ℕ, m = 1+q*k) (x : L) :
    kth q (x^m) = kth q x := by
  obtain ⟨k,rfl⟩ := e
  by_cases h : x = 0
  · simp [h, pow_add]
  exact kth_eq.mpr ⟨x^k,pow_ne_zero k h,by rw [pow_add,pow_one,Nat.mul_comm q, pow_mul]⟩

end D2
