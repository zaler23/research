import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Shared D2 definitions. Subspaces live in a field L with scalars from a finite constant subfield F. -/
open scoped Pointwise BigOperators Classical
open Submodule
noncomputable section
namespace D2

variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L]
/-- Rational-valued event indicator. -/
def mark (p : Prop) : ℚ := if p then 1 else 0

/-- Directional non-shattering condition before establishing a dominant color. -/
def NoAffine (F : Type*) [Field F] [Algebra F L] (col : L → Γ) (n : ℕ) : Prop :=
  ¬∃ (x y : Fin n → L) (h : Fin n → Γ) (u : Set (Fin n) → F),
     ∀ (S : Set (Fin n)) (i : Fin n), col (x i + u S • y i) = h i ↔ i ∈ S

def NoTranslate (col : L → Γ) (n : ℕ) : Prop :=
  ¬∃ (z : Fin n → L) (h : Fin n → Γ) (u : Set (Fin n) → L),
    ∀ (S : Set (Fin n)) (i : Fin n), col (z i + u S) = h i ↔ i ∈ S

def Line (F : Type*) [Field F] [Algebra F L] [Fintype F]
    (col : L → Γ) (δ : ℚ) : Prop :=
  ∀ x y : L, ∃ h : Γ, (𝔼 a : F, mark (col (x + a • y) ≠ h)) ≤ δ

/-- Single-vector test for dominant-color equivalence, allowing t = 0. -/
def Eqv (C : Submodule F L → Γ) (A B : Submodule F L) : Prop :=
  ∀ t : L, C (A ⊔ F ∙ t) = C (B ⊔ F ∙ t)

structure Evidence (col : L → Γ) (C : Submodule F L → Γ) (n : ℕ) : Prop where
  add : ∀ {A B W : Submodule F L}, A.FG → B.FG → W.FG → Eqv C A B →
      Eqv C (A ⊔ W) (B ⊔ W)
  scale : ∀ {A B : Submodule F L}, A.FG → B.FG → Eqv C A B →
      ∀ x : L, Eqv C (x • A) (x • B)
  unit : ∀ {W : Submodule F L}, W.FG → W ≠ ⊥ → ∀ x : L, x ≠ 0 →
      C (x • W) = C W → col x = col 1
  drop : ∀ s : Finset L, s.card = n → ∃ a ∈ s,
      Eqv C (span F (↑s : Set L)) (span F (↑(s.erase a) : Set L))

end D2
