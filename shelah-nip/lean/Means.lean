import Base
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators Pointwise Classical
open Submodule Finset
noncomputable section
namespace D2
variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L] [Fintype F]
variable {A B W : Submodule F L}

/-- Averages are used only on finitely generated subspaces; values on other inputs are irrelevant. -/
@[instance_reducible] def finW (h : W.FG) : Fintype W := by
  letI := Module.Finite.of_fg h
  letI : Finite W := Module.finite_of_finite F
  exact Fintype.ofFinite _

def av (W : Submodule F L) (f : L → ℚ) : ℚ :=
  if h : W.FG then @Finset.expect W ℚ _ _ (@Finset.univ W (finW h)) (fun x => f x) else 0

theorem av_repr (h : W.FG) (f : L → ℚ) :
    av W f = (letI := finW h; 𝔼 x : W, f x) := by
  rw [av, dite_eq_left h]

theorem av_congr (h : W.FG) {f g : L → ℚ} (he : ∀ x ∈ W, f x = g x) :
    av W f = av W g := by
  rw [av_repr h, av_repr h]
  exact expect_congr rfl fun x _ => he x x.2

theorem av_le (h : W.FG) {f : L → ℚ} {c : ℚ} (he : ∀ x ∈ W, f x ≤ c) :
    av W f ≤ c := by
  let := finW h
  rw [av_repr h]
  exact expect_le univ_nonempty fun x _ => he x x.2

theorem le_av (h : W.FG) {f : L → ℚ} {c : ℚ} (he : ∀ x ∈ W, c ≤ f x) :
    c ≤ av W f := by
  let := finW h
  rw [av_repr h]
  exact le_expect univ_nonempty fun x _ => he x x.2

theorem av_mono (h : W.FG) {f g : L → ℚ} (he : ∀ x ∈ W, f x ≤ g x) :
    av W f ≤ av W g := by
  rw [av_repr h, av_repr h]
  exact expect_le_expect fun x _ => he x x.2

theorem av_some (h : W.FG) {f : L → ℚ} {c : ℚ} (he : av W f ≤ c) :
    ∃ x ∈ W, f x ≤ c := by
  let := finW h
  rw [av_repr h] at he
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty he
  exact ⟨x, x.2, hx⟩

theorem av_const (h : W.FG) (c : ℚ) : av W (fun _ => c) = c := by
  let := finW h
  rw [av_repr h]
  exact Fintype.expect_const _

theorem av_add (h : W.FG) (f g : L → ℚ) :
    av W (fun x => f x + g x) = av W f + av W g := by
  rw [av_repr h, av_repr h, av_repr h]
  exact expect_add_distrib _ _ _

theorem av_sum (h : W.FG) {ι : Type*} [Fintype ι] (f : L → ι → ℚ) :
    av W (fun x => ∑ i, f x i) = ∑ i, av W (fun x => f x i) := by
  let := finW h
  simp only [av_repr h]
  exact expect_sum_comm _ _ _

theorem av_comm (hA : A.FG) (hB : B.FG) (f : L → L → ℚ) :
    av A (fun a => av B (f a)) = av B (fun b => av A fun a => f a b) := by
  let := finW hA
  let := finW hB
  simp only [av_repr hA, av_repr hB]
  exact expect_comm _ _ _

theorem av_exp (h : W.FG) {ι : Type*} [Fintype ι] (f : L → ι → ℚ) :
    av W (fun x => 𝔼 i, f x i) = 𝔼 i, av W (fun x => f x i) := by
  let := finW h
  simp only [av_repr h]
  exact expect_comm _ _ _

theorem av_shift (h : W.FG) {a : L} (ha : a ∈ W) (f : L → ℚ) :
    av W (fun x => f (x + a)) = av W f := by
  let := finW h
  rw [av_repr h, av_repr h]
  exact Fintype.expect_equiv (Equiv.addRight (⟨a,ha⟩ : W)) _ _ fun _ => rfl


/-- Averaging uniformly over two subspaces equals the uniform average over their sum, even with large intersection. -/
theorem av_sup (hA : A.FG) (hB : B.FG) (f : L → ℚ) :
    av (A ⊔ B) f = av A fun a => av B fun b => f (a+b) := by
  have hS := hA.sup hB
  refine Eq.trans ?_ (av_const hS (av A fun a => av B fun b => f (a+b)))
  calc
    _ = av A (fun a => av B (fun b => av (A ⊔ B) fun z => f (z+(a+b)))) := by
      symm
      refine Eq.trans ?_ (av_const hA _)
      refine av_congr hA fun a ha => Eq.trans ?_ (av_const hB _)
      exact av_congr hB fun b hb => av_shift hS (Submodule.add_mem_sup ha hb) f
    _ = av (A ⊔ B) (fun z => av A (fun a => av B (fun b => f (z+(a+b))))) := by
      simp only [av_comm hB hS (fun b z => f (z + (_ + b)))]
      rw [av_comm hA hS]
    _ = _ := by
      refine av_congr hS ?_
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
      refine Eq.trans ?_ (av_shift hA hx (fun a => av B fun b => f (a + b)))
      refine av_congr hA fun a _ => ?_
      refine Eq.trans ?_ (av_shift hB hy (fun b => f ((a+x)+b)))
      exact av_congr hB fun b _ => by congr 1; abel

/-- A surjective additive map pushes the uniform average forward. -/
theorem av_image {T : Type*} [AddCommGroup T] [Fintype T] (hW : W.FG)
    (g : T → L) (gadd : ∀ x y, g (x+y) = g x + g y)
    (ge : ∀ x, x ∈ W ↔ ∃ a, g a = x) (f : L → ℚ) :
    av W f = 𝔼 a : T, f (g a) := by
  calc
    _ = 𝔼 a : T, av W (fun x => f (x+g a)) := by
      symm
      refine Eq.trans ?_ (Fintype.expect_const (ι:=T) _)
      exact expect_congr rfl fun a _ => av_shift hW ((ge _).mpr ⟨a,rfl⟩) _
    _ = av W (fun x => 𝔼 a : T, f (x+g a)) := (av_exp hW _).symm
    _ = _ := by
      refine Eq.trans ?_ (av_const hW _)
      refine av_congr hW ?_
      intro x hx
      obtain ⟨a,rfl⟩ := (ge _).mp hx
      exact Fintype.expect_equiv (Equiv.addLeft a) _ _ fun b => congrArg f (gadd a b).symm

theorem av_line (F : Type*) [Field F] [Algebra F L] [Fintype F] (w : L) (f : L → ℚ) :
    av (F ∙ w) f = 𝔼 t : F, f (t • w) :=
  av_image (fg_span_singleton _) (fun t : F => t • w) (fun a b => add_smul a b w)
    (fun _ => mem_span_singleton) f

omit [Fintype F] in
theorem fg_scale (h : W.FG) (x : L) : (x • W).FG := by
  obtain ⟨s, rfl⟩ := h
  rw [smul_span]
  exact fg_span (s.finite_toSet.image _)

theorem av_scale (h : W.FG) (x : L) (f : L → ℚ) :
    av (x • W) f = av W (fun w => f (x*w)) := by
  let := finW h
  rw [av_repr h]
  apply av_image (fg_scale h x) (fun w : W => x*w) (fun a b => mul_add x a b) _ f
  intro t
  rw [mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,e⟩,fun ⟨a,e⟩ => ⟨a,a.2,e⟩⟩

end D2
