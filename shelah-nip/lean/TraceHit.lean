import TraceAlgebra

/-! Frobenius recognizes a constant subfield and trace tests shatter its basis. -/

open scoped Pointwise BigOperators Classical
open Submodule
noncomputable section

namespace D2

variable {L : Type*} [Field L] {p q m n : ℕ} [Fact p.Prime]

private theorem trace_patterns (E : Type*) [Field E] [Fintype E] [CharP E p]
    [Algebra (ZMod p) E] (h : n ≤ Module.finrank (ZMod p) E) :
    ∃ (z : Fin n → E) (a : Set (Fin n) → E),
      ∀ (S : Set (Fin n)) (i : Fin n),
        Algebra.trace (ZMod p) E (a S * z i) = 0 ↔ i ∈ S := by
  let : Module.Finite (ZMod p) E := Module.Finite.of_finite
  let B := Module.finBasis (ZMod p) E
  let j := Fin.castLEEmb h
  let v (S : Set (Fin n)) (k : Fin (Module.finrank (ZMod p) E)) : ZMod p :=
    if k ∈ j '' S then 0 else 1
  let a (S : Set (Fin n)) : E :=
    B.traceDual.repr.symm (Finsupp.equivFunOnFinite.symm (v S))
  refine ⟨fun i => B (j i), a, ?_⟩
  intro S i
  have ht : Algebra.trace (ZMod p) E (a S * B (j i)) = v S (j i) := by
    rw [← Algebra.traceForm_apply, ← Module.Basis.traceDual_repr_apply]
    simp [a]
  rw [ht]
  simp [v]

variable [CharP L p]

private theorem frobenius_color_test (C D : Subfield L) [Fintype C] [Fintype D]
    (hc : Fintype.card C = p ^ m) (he : ∃ k : ℕ, p ^ m = 1 + q * k) (b : L)
    (hsep : Set.InjOn (fun u : L => kth q (b-u)) (D : Set L)) {u : L} (hu : u ∈ D) :
    kth q (b ^ (p ^ m) - u) = kth q (b-u) ↔ u ∈ C := by
  let : CharP D p := D.charP p
  let φ := iterateFrobenius L p m
  have hsurj : Function.Surjective (iterateFrobenius D p m) :=
    Function.Injective.surjective_of_finite (Equiv.refl D)
      (iterateFrobenius D p m).injective
  obtain ⟨w, hwu⟩ := hsurj ⟨u, hu⟩
  have hw : φ (w : L) = u := congrArg (fun d : D => (d : L)) hwu
  have hcolor : kth q (φ b - u) = kth q (b-(w:L)) := by
    rw [← hw, ← map_sub]
    exact kth_exp he _
  change kth q (φ b - u) = kth q (b-u) ↔ u ∈ C
  constructor
  · intro h
    have hwu' : (w : L) = u := hsep w.property hu (hcolor.symm.trans h)
    apply (sub_mem_iff_pow C u).mpr
    rw [hc]
    change φ u = u
    exact hwu' ▸ hw
  · intro h
    have hpow := (sub_mem_iff_pow C u).mp h
    rw [hc] at hpow
    change φ u = u at hpow
    have hw' : (w : L) = u := φ.injective (hw.trans hpow.symm)
    simpa only [hw'] using hcolor

/-- The absence of trace shattering gives a fixed finite subfield in which every
translate has a collision of Kummer colors. -/
theorem trace_hit (C D : Subfield L) [Fintype C] [Fintype D] (hCD : C ≤ D)
    (hc : Fintype.card C = p ^ m) (hd : Fintype.card D = p ^ (p * m))
    (hm : n ≤ m) (he : ∃ k : ℕ, p ^ m = 1 + q * k)
    (hn : NoTrace L p q n) :
    Hit q (Finset.univ.image fun d : D => (d : L)) := by
  intro b _
  by_contra hno
  have hsep : Set.InjOn (fun u : L => kth q (b-u)) (D : Set L) := by
    intro u hu v hv h
    by_contra hne
    apply hno
    exact ⟨u, Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩,
      v, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩, hne, h⟩
  let : CharP C p := C.charP p
  let : Algebra (ZMod p) C := ZMod.algebra C p
  let : Module.Finite (ZMod p) C := Module.Finite.of_finite
  have hdeg : Module.finrank (ZMod p) C = m := by
    have hf := Module.card_eq_pow_finrank (K := ZMod p) (V := C)
    rw [ZMod.card, hc] at hf
    exact Nat.pow_right_injective (show 2 ≤ p from (Fact.out : p.Prime).two_le) hf.symm
  obtain ⟨z, a, hp⟩ := trace_patterns (p := p) C (n := n) (hdeg.symm ▸ hm)
  apply hn
  refine ⟨fun i => (z i : L), fun S => (a S : L), fun _ => b ^ (p ^ m), fun _ => b, ?_⟩
  intro S i
  constructor
  · rintro ⟨u, hroot, hcoset⟩
    have ha : (a S : L) * (z i : L) ∈ C := C.mul_mem (a S).property (z i).property
    have huD := TraceAlgebra.artinSchreierRoot_mem C D hc hd hroot ha
    have huC := (frobenius_color_test C D hc he b hsep huD).mp hcoset
    apply (hp S i).mp
    exact (TraceAlgebra.trace_eq_zero_iff_exists_artinSchreier C _).mpr
      ⟨⟨u, huC⟩, Subtype.ext hroot⟩
  · intro hi
    obtain ⟨u, hu⟩ := (TraceAlgebra.trace_eq_zero_iff_exists_artinSchreier C _).mp
      ((hp S i).mpr hi)
    refine ⟨(u : L), congrArg (fun w : C => (w : L)) hu, ?_⟩
    exact (frobenius_color_test C D hc he b hsep (hCD u.property)).mpr u.property

end D2
