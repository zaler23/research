import Affine
import Breadth
import Kummer
import RingBuild
import Mathlib.Tactic.Positivity
open scoped Pointwise Classical
open Submodule Finset
noncomputable section
namespace D2
variable {L : Type*} [Field L] {q k n : ℕ}

/-- Pattern-avoidance bound for a fixed ring formula in L; k does not depend on the chosen constant subfield. -/
def NoPatterns (L : Type*) [Field L] (q k : ℕ) : Prop :=
  ¬ ∃ (x y : Fin k → L) (h : Fin k → Set L) (u : Set (Fin k) → L),
     ∀ S i, kth q (x i + u S*y i) = h i ↔ i ∈ S

theorem NoPatterns.on_constants (h : NoPatterns L q k) (F : Subfield L) :
    NoAffine F (kth (L:=L) q) k := by
  rintro ⟨a,b,c,u,hp⟩
  exact h ⟨a,b,c,fun S => algebraMap F L (u S),fun S i => by
    simpa only [Algebra.smul_def] using hp S i⟩

def points (D : Subfield L) [Fintype D] := univ.image (fun d : D => (d:L))

theorem line_of_hit (F D : Subfield L) [Fintype F] [Fintype D] (leDF : D ≤ F)
    (hp : NoPatterns L q k) (hc : Hit q (points D))
    {δ : ℚ} (hδ : 0 < δ) (hQ : 2*Fintype.card D ≤ Fintype.card F)
    (hs : (2:ℚ)^k < Fintype.card F *
        (min ((2 * (Fintype.card D : ℚ)^2)⁻¹) δ)^k) :
    Line F (kth (L:=L) q) δ := by
  let j := Subfield.inclusion leDF
  let S : Finset F := univ.image j
  have card : S.card = Fintype.card D := by
    rw [show S = _ from rfl,card_image_of_injective _ j.injective,card_univ]
  have hd : 1 < S.card := card.symm ▸ Fintype.one_lt_card
  refine line_of_finite_collisions S hd (by rwa [card]) (hp.on_constants F) hδ
    (by rwa [card]) (kth_scale q) ?_
  intro b hb
  have hnot : b ∉ points D := by
    intro h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact hb (j d) (mem_image_of_mem _ (mem_univ d)) rfl
  obtain ⟨u,hu,v,hv,hne,he⟩ := hc b hnot
  obtain ⟨u,_,rfl⟩ := mem_image.mp hu
  obtain ⟨v,_,rfl⟩ := mem_image.mp hv
  exact ⟨j u,mem_image_of_mem _ (mem_univ u),j v,mem_image_of_mem _ (mem_univ v),
    fun huv => hne (congrArg Subtype.val (j.injective huv)),he⟩

/-- Explicit quantifier order: fix the line and breadth bounds and D first, then choose F. -/
theorem thresholds (n k d : ℕ) (hn : 2 ≤ n) (hd : 1 < d) :
    ∃ (δ : ℚ) (N : ℕ), 0 < δ ∧ (n : ℚ)*(2^n*(2*δ)) < 1 ∧
    ∀ Q : ℕ, N ≤ Q → n ≤ Q ∧ 2*d ≤ Q ∧
      4*δ+1/(Q:ℚ)<1/2 ∧ (2:ℚ)^k < (Q:ℚ)*(min ((2*(d:ℚ)^2)⁻¹) δ)^k := by
  have hp : (0:ℚ) < n := Nat.cast_pos.mpr (by omega)
  have hd' : (0:ℚ) < d := Nat.cast_pos.mpr (by omega)
  let δ : ℚ := min (1/32) (1/(4*(n:ℚ)*2^n))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : (n:ℚ)*(2^n*(2*δ)) < 1 := by
    have he : δ * (4*(n:ℚ)*2^n) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  let r := min ((2*(d:ℚ)^2)⁻¹) δ
  have hr : 0 < r^k := pow_pos (by unfold r; positivity) _
  obtain ⟨m,hm⟩ := exists_nat_gt ((2:ℚ)^k/r^k)
  refine ⟨δ, m+n+2*d+8, hδ,hsmall,?_⟩
  intro Q hQ
  refine ⟨by omega, by omega, ?_,?_⟩
  · have pq : (8:ℚ) ≤ Q := by exact_mod_cast (show 8 ≤ Q by omega)
    have h1 : 1 / (Q:ℚ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) pq
    have h2 : δ ≤ 1/32 := min_le_left _ _
    linarith
  · exact (div_lt_iff₀ hr).mp (lt_of_lt_of_le hm (Nat.cast_le.mpr (by omega)))

def Bounded {F Γ : Type*} [Field F] [Algebra F L] (C : Submodule F L → Γ) (n : ℕ) (R : Subring L) : Prop :=
  ∀ x : L, x ∈ R ↔ ∃ s : Finset L, s.card < n ∧ span F (s : Set L) ≠ ⊥ ∧
     Eqv C (span F (s : Set L) ⊔ x • span F (s : Set L)) (span F (s : Set L))

def LocalTest (R : Subring L) : Prop :=
  ∀ a b : L, a ∈ R → b ∈ R → a + b = 1 →
    (a ≠ 0 ∧ a⁻¹ ∈ R) ∨ (b ≠ 0 ∧ b⁻¹ ∈ R)


/-- Combine a fixed collision window, two fixed non-shattering bounds, and arbitrarily large finite subfields. -/
theorem build_from_hit (D : Subfield L) [Fintype D]
    (large : ∀ N : ℕ, ∃ (F : Subfield L) (_ : Fintype F), D ≤ F ∧ N ≤ Fintype.card F)
    (hc : Hit q (points D)) (hp : NoPatterns L q k)
    (ht : NoTranslate (kth (L:=L) q) n) (hn : 2 ≤ n)
    (hq : ∃ x : L, x ≠ 0 ∧ kth q x ≠ kth q 1) :
    ∃ (F : Subfield L) (_ : Fintype F) (δ : ℚ) (hl : Line F (kth (L:=L) q) δ)
      (R : Subring L), 4*δ + 1/(Fintype.card F:ℚ)<1/2 ∧
      Bounded (chief hl) n R ∧ R ≠ ⊤ ∧
      (∀ x : L, x ∈ R → x⁻¹ ∈ R → x ≠ 0 → kth q x = kth q 1) ∧
      (LocalTest R → ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) := by
  obtain ⟨δ,N,hd,he,h⟩ := thresholds n k (Fintype.card D) hn Fintype.one_lt_card
  obtain ⟨F,I,l,hQ⟩ := large N
  let _ : Fintype F := I
  obtain ⟨hnQ,hdQ,hδQ,hs⟩ := h (Fintype.card F) hQ
  have hl := line_of_hit F D l hp hc hd hdQ hs
  have e := evidence_of_line hl (kth_law q) ht he hδQ
  obtain ⟨R,hR,hproper,hunit,hval⟩ := e.buildRing hn hnQ hq
  exact ⟨F,I,δ,hl,R,hδQ,hR,hproper,hunit,hval⟩
end D2
#print axioms D2.build_from_hit
