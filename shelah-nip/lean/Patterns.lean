import DefinLogic
import Combine

/-! Instantiate finite-pattern ring-language NIP for the three concrete formulas. -/
open FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
namespace D2
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- For every fixed ring formula (with parameters from the ring), there is a finite length that cannot be shattered.
r indexes object variables and s indexes parameter tuples. -/
def RingNIP (L : Type*) [CommRing L] : Prop :=
  ∀ (r s : Type) [Finite r] [Finite s] (X : Set ((r ⊕ s) → L)), (Set.univ : Set L).Definable ring X →
    ∃ k : ℕ, 2 ≤ k ∧ ¬ ∃ (y : Fin k → s → L) (u : Set (Fin k) → r → L),
      ∀ S i, Sum.elim (u S) (y i) ∈ X ↔ i ∈ S

variable {L : Type*} [Field L]

theorem RingNIP.affine (h : RingNIP L) (q : ℕ) : ∃ k, 2 ≤ k ∧ NoPatterns L q k := by
  let X : Set ((Fin 1 ⊕ Fin 3) → L) :=
    {v | kth q (v (.inr 0) + v (.inl 0) * v (.inr 1)) = kth q (v (.inr 2))}
  have hx : (Set.univ : Set L).Definable ring X :=
    ring_kth_definable (ring_term_add (ring_term_var _) (ring_term_mul
      (ring_term_var _) (ring_term_var _))) (ring_term_var _) _
  obtain ⟨k,hk,hn⟩ := h (Fin 1) (Fin 3) X hx
  refine ⟨k,hk,?_⟩
  rintro ⟨x,y,c,u,he⟩
  let a (i : Fin k) := x i + u Set.univ * y i
  have ha (i : Fin k) : kth q (a i) = c i := (he Set.univ i).mpr (Set.mem_univ i)
  apply hn
  refine ⟨fun i => ![x i,y i,a i],fun S => ![u S],fun S i => ?_⟩
  change kth q (x i + u S * y i) = kth q (a i) ↔ _
  rw [ha i]
  exact he S i

theorem RingNIP.translations (h : RingNIP L) (q : ℕ) :
    ∃ n, 2 ≤ n ∧ NoTranslate (kth (L:=L) q) n := by
  obtain ⟨n,hn,hp⟩ := h.affine q
  refine ⟨n,hn,?_⟩
  rintro ⟨x,c,u,he⟩
  apply hp
  exact ⟨x,fun _ => 1,c,u,fun S i => by simpa only [mul_one] using he S i⟩

theorem trace_definable (p q : ℕ) : (Set.univ : Set L).Definable ring
    {v : (Fin 3 ⊕ Fin 1) → L | TraceTest p q (v (.inl 0)) (v (.inl 1)) (v (.inl 2))
      (v (.inr 0))} := by
  let T : Set (((Fin 3 ⊕ Fin 1) ⊕ Fin 1) → L) := {w |
    (w (.inr 0))^p - w (.inr 0) = w (.inl (.inl 0)) * w (.inl (.inr 0)) ∧
    kth q (w (.inl (.inl 1)) - w (.inr 0)) = kth q (w (.inl (.inl 2)) - w (.inr 0))}
  have ht : (Set.univ : Set L).Definable ring T := by
    exact (ring_eq_definable
      (ring_term_sub (ring_term_pow (ring_term_var _) _) (ring_term_var _))
      (ring_term_mul (ring_term_var _) (ring_term_var _))).inter
      (ring_kth_definable (ring_term_sub (ring_term_var _) (ring_term_var _))
        (ring_term_sub (ring_term_var _) (ring_term_var _)) _)
  convert ht.exists_of_finite using 1
  ext v
  exact ⟨fun ⟨u,hu⟩ => ⟨fun _ => u,hu⟩,fun ⟨u,hu⟩ => ⟨u 0,hu⟩⟩

theorem RingNIP.trace (h : RingNIP L) (p q : ℕ) :
    ∃ n, 2 ≤ n ∧ NoTrace L p q n := by
  obtain ⟨n,hn,hp⟩ := h (Fin 3) (Fin 1) _ (trace_definable p q)
  refine ⟨n,hn,?_⟩
  rintro ⟨z,a,B,b,hz⟩
  exact hp ⟨fun i => ![z i],fun S => ![a S,B S,b S],hz⟩

end D2
