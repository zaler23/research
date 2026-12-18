import Base
import Mathlib.LinearAlgebra.Lagrange

/-! The subspace equivalence yields a single bounded-parameter proper subring. -/

open scoped Pointwise BigOperators Classical
open Submodule
noncomputable section

namespace D2

variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L]
variable {C : Submodule F L → Γ} {col : L → Γ} {n : ℕ}

private theorem eqv_refl (A : Submodule F L) : Eqv C A A :=
  fun _ => rfl

private theorem eqv_symm {A B : Submodule F L} (h : Eqv C A B) : Eqv C B A :=
  fun t => (h t).symm

private theorem eqv_trans {A B Z : Submodule F L} (h₁ : Eqv C A B)
    (h₂ : Eqv C B Z) : Eqv C A Z :=
  fun t => (h₁ t).trans (h₂ t)

private theorem eqv_color {A B : Submodule F L} (h : Eqv C A B) : C A = C B := by
  simpa using h 0

private theorem fg_scale {A : Submodule F L} (hA : A.FG) (x : L) : (x • A).FG := by
  rw [Submodule.pointwise_smul_def]
  exact hA.map _

private theorem eqv_sup (e : Evidence col C n) {A B Z T : Submodule F L}
    (hA : A.FG) (hB : B.FG) (hZ : Z.FG) (hT : T.FG)
    (h₁ : Eqv C A B) (h₂ : Eqv C Z T) : Eqv C (A ⊔ Z) (B ⊔ T) := by
  refine eqv_trans (e.add hA hB hZ h₁) ?_
  simpa only [sup_comm] using e.add hZ hT hB h₂

private theorem eqv_shrink (e : Evidence col C n) {A B T : Submodule F L}
    (hA : A.FG) (hB : B.FG) (hT : T.FG) (hTB : T ≤ B)
    (h : Eqv C (A ⊔ B) A) : Eqv C (A ⊔ T) A := by
  have hadd := e.add (hA.sup hB) hA hT h
  rw [sup_assoc, sup_eq_left.mpr hTB] at hadd
  exact eqv_trans (eqv_symm hadd) h

private theorem fg_product {A B : Submodule F L} (hA : A.FG) (hB : B.FG) :
    (A * B).FG := by
  obtain ⟨s, hs, rfl⟩ := Submodule.fg_def.mp hA
  obtain ⟨t, ht, rfl⟩ := Submodule.fg_def.mp hB
  rw [Submodule.span_mul_span]
  exact Submodule.fg_span (hs.mul ht)

private theorem eqv_product (e : Evidence col C n) {A B Z : Submodule F L}
    (hA : A.FG) (hB : B.FG) (hZ : Z.FG) (h : Eqv C A B) :
    Eqv C (A * Z) (B * Z) := by
  refine Submodule.fg_induction (motive := fun P _ => Eqv C (A * P) (B * P)) ?_ ?_ Z hZ
  · intro z
    rw [Submodule.mul_comm A, Submodule.mul_comm B, Submodule.span_singleton_mul,
      Submodule.span_singleton_mul]
    exact e.scale hA hB h z
  · intro P Q hP hQ ihP ihQ
    rw [Submodule.mul_sup, Submodule.mul_sup]
    exact eqv_sup e (fg_product hA hP) (fg_product hB hP)
      (fg_product hA hQ) (fg_product hB hQ) ihP ihQ

private theorem span_finset_fg (s : Finset L) : (span F (s : Set L)).FG :=
  Submodule.fg_span s.finite_toSet

private theorem span_finset_union (s t : Finset L) :
    span F (↑(s ∪ t) : Set L) = span F (s : Set L) ⊔ span F (t : Set L) := by
  rw [Finset.coe_union, Submodule.span_union]

private theorem drop_larger (e : Evidence col C n) (s : Finset L) (hn : n ≤ s.card) :
    ∃ a ∈ s, Eqv C (span F (s : Set L)) (span F (↑(s.erase a) : Set L)) := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hn
  obtain ⟨a, hat, hdrop⟩ := e.drop t ht
  let u := s \ t
  have hu : a ∉ u := by simp [u, hat]
  have htu : t ∪ u = s := Finset.union_sdiff_of_subset hts
  have hteu : t.erase a ∪ u = s.erase a := by
    rw [← htu, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hu]
  refine ⟨a, hts hat, ?_⟩
  simpa only [← span_finset_union, htu, hteu] using
    e.add (span_finset_fg (F := F) t) (span_finset_fg (F := F) (t.erase a))
      (span_finset_fg (F := F) u) hdrop

private theorem compress (e : Evidence col C n) (W : Submodule F L) (hW : W.FG) :
    ∃ s : Finset L, s.card < n ∧ Eqv C W (span F (s : Set L)) := by
  obtain ⟨s, rfl⟩ := hW
  suffices ∀ t : Finset L, ∃ u : Finset L, u.card < n ∧
      Eqv C (span F (t : Set L)) (span F (u : Set L)) by exact this s
  intro t
  induction ht : t.card using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    by_cases hsmall : t.card < n
    · exact ⟨t, hsmall, eqv_refl _⟩
    · obtain ⟨a, hat, hdrop⟩ := drop_larger e t (Nat.le_of_not_gt hsmall)
      have hlt : (t.erase a).card < k := by
        rw [← ht]
        exact Finset.card_erase_lt_of_mem hat
      obtain ⟨u, huc, hu⟩ := ih (t.erase a).card hlt (t.erase a) rfl
      exact ⟨u, huc, eqv_trans hdrop hu⟩

private theorem nonzero_eqv (e : Evidence col C n)
    (hproper : ∃ x : L, x ≠ 0 ∧ col x ≠ col 1)
    {A B : Submodule F L} (hA : A.FG) (hB : B.FG) (hne : A ≠ ⊥) (h : Eqv C A B) :
    B ≠ ⊥ := by
  rintro rfl
  obtain ⟨x, hx, hcol⟩ := hproper
  have hs := eqv_color (e.scale hA hB h x)
  rw [Submodule.smul_bot'] at hs
  exact hcol (e.unit hA hne x hx (hs.trans (eqv_color h).symm))

private def Stab (e : Evidence col C n) (W : Submodule F L) (hW : W.FG) : Subring L where
  carrier := {x : L | Eqv C (W ⊔ x • W) W}
  zero_mem' := by
    change Eqv C (W ⊔ (0 : L) • W) W
    have hz : (0 : L) • W = ⊥ := by
      apply eq_bot_iff.mpr
      intro a ha
      obtain ⟨u, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
      simp
    rw [hz, sup_bot_eq]
    exact eqv_refl W
  one_mem' := by
    change Eqv C (W ⊔ (1 : L) • W) W
    simp only [one_smul, sup_idem]
    exact eqv_refl W
  add_mem' := by
    intro x y hx hy
    change Eqv C (W ⊔ x • W) W at hx
    change Eqv C (W ⊔ y • W) W at hy
    change Eqv C (W ⊔ (x + y) • W) W
    apply eqv_shrink e hW ((fg_scale hW x).sup (fg_scale hW y))
      (fg_scale hW (x + y))
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
      rw [add_smul]
      exact Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem_pointwise_smul _ _ _ hu,
        _, Submodule.smul_mem_pointwise_smul _ _ _ hu, rfl⟩
    · rw [← sup_assoc]
      exact eqv_trans (e.add (hW.sup (fg_scale hW x)) hW (fg_scale hW y) hx) hy
  mul_mem' := by
    intro x y hx hy
    change Eqv C (W ⊔ x • W) W at hx
    change Eqv C (W ⊔ y • W) W at hy
    change Eqv C (W ⊔ (x * y) • W) W
    have hh := e.scale (hW.sup (fg_scale hW y)) hW hy x
    rw [Submodule.smul_sup', smul_smul] at hh
    have hjoin := e.add ((fg_scale hW x).sup (fg_scale hW (x * y)))
      (fg_scale hW x) hW hh
    have hall : Eqv C (W ⊔ (x • W ⊔ (x * y) • W)) W :=
      eqv_trans (by simpa only [sup_comm W] using hjoin) hx
    exact eqv_shrink e hW ((fg_scale hW x).sup (fg_scale hW (x * y)))
      (fg_scale hW (x * y)) le_sup_right hall
  neg_mem' := by
    intro x hx
    change Eqv C (W ⊔ x • W) W at hx
    change Eqv C (W ⊔ -x • W) W
    have hneg : -x • W = x • W := by
      ext a
      simp only [Submodule.mem_smul_pointwise_iff_exists]
      constructor <;> rintro ⟨u, hu, rfl⟩ <;>
        exact ⟨-u, W.neg_mem hu, by simp [smul_eq_mul]⟩
    rw [hneg]
    exact hx

private theorem stab_characterization (e : Evidence col C n) {W Z : Submodule F L}
    (hW : W.FG) (hZ : Z.FG) (h : Eqv C W Z) (x : L) : x ∈ Stab e W hW ↔ x ∈ Stab e Z hZ := by
  change Eqv C (W ⊔ x • W) W ↔ Eqv C (Z ⊔ x • Z) Z
  have hsup := eqv_sup e hW hZ (fg_scale hW x) (fg_scale hZ x) h (e.scale hW hZ h x)
  exact ⟨fun hx => eqv_trans (eqv_symm hsup) (eqv_trans hx h),
    fun hx => eqv_trans hsup (eqv_trans hx (eqv_symm h))⟩

private theorem stab_grow (e : Evidence col C n) {W Z : Submodule F L}
    (hW : W.FG) (hZ : Z.FG) : Stab e W hW ≤ Stab e (W * Z) (fg_product hW hZ) := by
  intro x hx
  change Eqv C (W ⊔ x • W) W at hx
  change Eqv C (W * Z ⊔ x • (W * Z)) (W * Z)
  have hh := eqv_product e (hW.sup (fg_scale hW x)) hW hZ hx
  rw [Submodule.sup_mul, smul_mul_assoc] at hh
  exact hh

private theorem stab_directed (e : Evidence col C n)
    {W Z : Submodule F L} (hW : W.FG) (hZ : Z.FG) :
    Stab e W hW ≤ Stab e (W * Z) (fg_product hW hZ) ∧
    Stab e Z hZ ≤ Stab e (W * Z) (fg_product hW hZ) := by
  refine ⟨stab_grow e hW hZ, ?_⟩
  simpa only [Submodule.mul_comm] using stab_grow e hZ hW

private def ringOf (e : Evidence col C n) : Subring L where
  carrier := {x : L | ∃ (W : Submodule F L) (hW : W.FG), W ≠ ⊥ ∧ x ∈ Stab e W hW}
  zero_mem' := ⟨F ∙ (1 : L), fg_span_singleton _, by simp,
    (Stab e _ _).zero_mem⟩
  one_mem' := ⟨F ∙ (1 : L), fg_span_singleton _, by simp,
    (Stab e _ _).one_mem⟩
  add_mem' := by
    rintro x y ⟨W, hW, Wne, hx⟩ ⟨Z, hZ, Zne, hy⟩
    obtain ⟨hleft, hright⟩ := stab_directed e hW hZ
    exact ⟨W * Z, fg_product hW hZ, by simp [Submodule.mul_eq_bot, Wne, Zne],
      (Stab e _ _).add_mem (hleft hx) (hright hy)⟩
  mul_mem' := by
    rintro x y ⟨W, hW, Wne, hx⟩ ⟨Z, hZ, Zne, hy⟩
    obtain ⟨hleft, hright⟩ := stab_directed e hW hZ
    exact ⟨W * Z, fg_product hW hZ, by simp [Submodule.mul_eq_bot, Wne, Zne],
      (Stab e _ _).mul_mem (hleft hx) (hright hy)⟩
  neg_mem' := by
    rintro x ⟨W, hW, Wne, hx⟩
    exact ⟨W, hW, Wne, (Stab e _ _).neg_mem hx⟩

private theorem ringOf_mem (e : Evidence col C n)
    (hproper : ∃ x : L, x ≠ 0 ∧ col x ≠ col 1) (x : L) :
    x ∈ ringOf e ↔ ∃ s : Finset L, s.card < n ∧ span F (s : Set L) ≠ ⊥ ∧
      Eqv C (span F (s : Set L) ⊔ x • span F (s : Set L)) (span F (s : Set L)) := by
  constructor
  · rintro ⟨W, hW, Wne, hx⟩
    obtain ⟨s, hs, he⟩ := compress e W hW
    have hfg := span_finset_fg (F := F) s
    exact ⟨s, hs, nonzero_eqv e hproper hW hfg Wne he,
      (stab_characterization e hW hfg he x).mp hx⟩
  · rintro ⟨s, _, hne, hx⟩
    exact ⟨span F (s : Set L), span_finset_fg s, hne, hx⟩

private theorem ringOf_unit (e : Evidence col C n) {x : L}
    (hx : x ∈ ringOf e) (hinv : x⁻¹ ∈ ringOf e) (hne : x ≠ 0) : col x = col 1 := by
  obtain ⟨W, hW, Wne, hx⟩ := hx
  obtain ⟨Z, hZ, Zne, hinv⟩ := hinv
  obtain ⟨hleft, hright⟩ := stab_directed e hW hZ
  let P := W * Z
  have hp : P.FG := fg_product hW hZ
  have hn : P ≠ ⊥ := by simp [P, Submodule.mul_eq_bot, Wne, Zne]
  have hhx : Eqv C (P ⊔ x • P) P := hleft hx
  have hhy : Eqv C (P ⊔ x⁻¹ • P) P := hright hinv
  have hs := e.scale (hp.sup (fg_scale hp x⁻¹)) hp hhy x
  rw [Submodule.smul_sup', smul_smul, mul_inv_cancel₀ hne, one_smul, sup_comm] at hs
  exact e.unit hp hn x hne (eqv_color (eqv_trans (eqv_symm hs) hhx))

private theorem ringOf_proper (e : Evidence col C n)
    (hproper : ∃ x : L, x ≠ 0 ∧ col x ≠ col 1) : ringOf e ≠ ⊤ := by
  intro heq
  obtain ⟨x, hx, hcol⟩ := hproper
  have hmem : x ∈ ringOf e := by simp [heq]
  have hinv : x⁻¹ ∈ ringOf e := by simp [heq]
  exact hcol (ringOf_unit e hmem hinv hx)


private theorem constant_mem_ringOf (e : Evidence col C n) (c : F) :
    algebraMap F L c ∈ ringOf e := by
  let W := F ∙ (1 : L)
  refine ⟨W, fg_span_singleton _, by simp [W], ?_⟩
  change Eqv C (W ⊔ algebraMap F L c • W) W
  have hle : algebraMap F L c • W ≤ W := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
    change algebraMap F L c * b ∈ W
    simpa only [Algebra.smul_def] using W.smul_mem c hb
  rw [sup_eq_left.mpr hle]
  exact eqv_refl W

/-- Bounded subspace witnesses yield a proper subring with color-trivial units. -/
theorem Evidence.stabilizerRing (e : Evidence col C n)
    (hproper : ∃ x : L, x ≠ 0 ∧ col x ≠ col 1) :
    ∃ R : Subring L,
      (∀ x : L, x ∈ R ↔ ∃ s : Finset L, s.card < n ∧ span F (s : Set L) ≠ ⊥ ∧
        Eqv C (span F (s : Set L) ⊔ x • span F (s : Set L)) (span F (s : Set L))) ∧
      R ≠ ⊤ ∧ (∀ x : L, x ∈ R → x⁻¹ ∈ R → x ≠ 0 → col x = col 1) := by
  exact ⟨ringOf e, ringOf_mem e hproper, ringOf_proper e hproper, fun _ => ringOf_unit e⟩

private def powerSpan (y : L) (d : ℕ) : Submodule F L :=
  span F (Set.range fun j : Fin d => y ^ (j : ℕ))

private theorem powerSpan_fg (y : L) (d : ℕ) : (powerSpan (F := F) y d).FG :=
  Submodule.fg_span (Set.finite_range _)

private theorem pow_mem_powerSpan {y : L} {k d : ℕ} (h : k < d) :
    y ^ k ∈ powerSpan (F := F) y d :=
  Submodule.subset_span ⟨⟨k, h⟩, rfl⟩

private theorem powerSpan_mono (y : L) {d m : ℕ} (h : d ≤ m) :
    powerSpan (F := F) y d ≤ powerSpan (F := F) y m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact pow_mem_powerSpan (lt_of_lt_of_le j.isLt h)

private theorem shift_powerSpan_le (y : L) (d : ℕ) :
    y • powerSpan (F := F) y d ≤ powerSpan (F := F) y (d + 1) := by
  rw [powerSpan, Submodule.smul_span]
  apply Submodule.span_le.mpr
  rintro a ha
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := Set.mem_smul_set.mp ha
  change y * y ^ (j : ℕ) ∈ powerSpan (F := F) y (d + 1)
  rw [← pow_succ']
  exact pow_mem_powerSpan (Nat.succ_lt_succ j.isLt)

private theorem powerSpan_succ_le (y : L) (d : ℕ) :
    powerSpan (F := F) y (d + 1) ≤ powerSpan (F := F) y d ⊔ F ∙ y ^ d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change y ^ (j : ℕ) ∈ powerSpan (F := F) y d ⊔ F ∙ y ^ d
  by_cases hj : (j : ℕ) < d
  · exact (le_sup_left : powerSpan (F := F) y d ≤ _)
      (pow_mem_powerSpan (F := F) hj)
  · have heq : (j : ℕ) = d := by have := j.isLt; omega
    rw [heq]
    exact (le_sup_right : F ∙ y ^ d ≤ _) (Submodule.mem_span_singleton_self _)

private theorem prod_affine_mem_powerSpan {ι : Type*} (s : Finset ι) (a : ι → F) (y : L) :
    (∏ i ∈ s, (1 + a i • y)) ∈ powerSpan (F := F) y (s.card + 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_powerSpan (F := F) (y := y) (k := 0) (d := 1) (by decide))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    let w := ∏ j ∈ s, (1 + a j • y)
    let W := powerSpan (F := F) y (s.card + 1 + 1)
    have h₁ : w ∈ W := powerSpan_mono y (Nat.le_succ _) ih
    have h₂ : y * w ∈ W := shift_powerSpan_le y _ (Submodule.smul_mem_pointwise_smul _ _ _ ih)
    have hs : a i • (y * w) ∈ W := W.smul_mem (a i) h₂
    change (1 + a i • y) * w ∈ W
    rw [add_mul, one_mul, Algebra.smul_mul_assoc]
    exact W.add_mem h₁ hs

private theorem lagrange_one_in_scaled_span {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (c : ι → F) (hc : Function.Injective c) (x : L)
    (hne : ∀ j ∈ s, x ≠ algebraMap F L (c j)) :
    (1 : L) ∈ (∏ j ∈ s, (x - algebraMap F L (c j))) •
      span F ((fun j => (x - algebraMap F L (c j))⁻¹) '' (s : Set ι)) := by
  let v : ι → L := fun j => algebraMap F L (c j)
  have hv : Function.Injective v := (FaithfulSMul.algebraMap_injective F L).comp hc
  have eq := Lagrange.eval_interpolate_not_at_node (v := v) (1 : ι → L) hne
  rw [Lagrange.interpolate_one hv.injOn hs, Polynomial.eval_one, Lagrange.eval_nodal] at eq
  simp only [Pi.one_apply, mul_one] at eq
  have hw (j : ι) : Lagrange.nodalWeight s v j =
      algebraMap F L (Lagrange.nodalWeight s c j) := by
    simp only [Lagrange.nodalWeight, map_prod, map_inv₀, map_sub, v]
  simp_rw [hw] at eq
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, ?_, eq.symm⟩
  apply Submodule.sum_mem
  intro j hj
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

private theorem normalized_factor (c : Fin n → F) (x : L) (i j : Fin n)
    (hj : j ≠ i) (hd : ∀ k, x - algebraMap F L (c k) ≠ 0) :
    ((x - algebraMap F L (c i))⁻¹) ^ (n - 1) *
      ((∏ k : Fin n, (x - algebraMap F L (c k))) * (x - algebraMap F L (c j))⁻¹) =
      ∏ k ∈ (Finset.univ.erase j).erase i,
        (1 + (c i - c k) • (x - algebraMap F L (c i))⁻¹) := by
  let f : Fin n → L := fun k => x - algebraMap F L (c k)
  let y := (f i)⁻¹
  change y ^ (n - 1) * ((∏ k : Fin n, f k) * (f j)⁻¹) = _
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ j), mul_assoc,
    mul_inv_cancel₀ (hd j), mul_one]
  have hcard : (Finset.univ.erase j).card = n - 1 := by simp
  rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have hi : i ∈ (Finset.univ : Finset (Fin n)).erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩
  rw [← Finset.prod_erase_mul _ (fun k => y * f k) hi]
  have hyi : y * f i = 1 := inv_mul_cancel₀ (hd i)
  rw [hyi, mul_one]
  apply Finset.prod_congr rfl
  intro k _
  rw [Algebra.smul_def, map_sub]
  change (f i)⁻¹ * f k = 1 + (algebraMap F L (c i) - algebraMap F L (c k)) * (f i)⁻¹
  calc
    (f i)⁻¹ * f k = y * f i + (algebraMap F L (c i) - algebraMap F L (c k)) * y := by
      dsimp only [y, f]
      ring
    _ = _ := by rw [hyi]

private theorem shifted_inverse_mem (e : Evidence col C n) [Fintype F]
    (hn : 2 ≤ n) (hcard : n ≤ Fintype.card F) (x : L)
    (hx : ∀ c : F, x ≠ algebraMap F L c) :
    ∃ c : F, (x - algebraMap F L c)⁻¹ ∈ ringOf e := by
  let ce : Fin n ↪ F := (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let c : Fin n → F := ce
  let f : Fin n → L := fun j => x - algebraMap F L (c j)
  let r : Fin n → L := fun j => (f j)⁻¹
  let P : L := ∏ j : Fin n, f j
  let s : Finset L := Finset.univ.image r
  have hf (j : Fin n) : f j ≠ 0 := sub_ne_zero.mpr (hx (c j))
  have hr : Function.Injective r := by
    intro i j hij
    exact ce.injective ((FaithfulSMul.algebraMap_injective F L)
      (sub_right_inj.mp (inv_injective hij)))
  have hs : s.card = n := by simp [s, Finset.card_image_of_injective _ hr]
  obtain ⟨a, ha, hdrop⟩ := e.drop s hs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  let y := r i
  let W := span F (s : Set L)
  let T := span F (↑(s.erase (r i)) : Set L)
  let W' := powerSpan (F := F) y (n - 1)
  let A : Submodule F L := y ^ (n - 1) • (P • W)
  let B : Submodule F L := y ^ (n - 1) • (P • T)
  have hW := span_finset_fg (F := F) s
  have hT := span_finset_fg (F := F) (s.erase (r i))
  have hA : A.FG := fg_scale (fg_scale hW P) _
  have hB : B.FG := fg_scale (fg_scale hT P) _
  have hW' : W'.FG := powerSpan_fg _ _
  have hscale : Eqv C A B :=
    e.scale (fg_scale hW P) (fg_scale hT P) (e.scale hW hT hdrop P) _
  have hone : (1 : L) ∈ P • W := by
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hspan : (↑s : Set L) = r '' (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
      Finset.coe_image
    change (1 : L) ∈ P • span F (s : Set L)
    rw [hspan]
    exact lagrange_one_in_scaled_span Finset.univ huniv c ce.injective x (fun j _ => hx (c j))
  have haPow : y ^ (n - 1) ∈ A := by
    have hh := Submodule.smul_mem_pointwise_smul _ (y ^ (n - 1)) (P • W) hone
    simpa [A, smul_eq_mul] using hh
  have hbSub : B ≤ W' := by
    change y ^ (n - 1) • (P • span F (↑(s.erase (r i)) : Set L)) ≤ W'
    rw [smul_smul, Submodule.smul_span]
    apply Submodule.span_le.mpr
    rintro b hb
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hb
    obtain ⟨huri, hus⟩ := Finset.mem_erase.mp hu
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hus
    subst u
    have hj : j ≠ i := fun h => huri (congrArg r h)
    change (y ^ (n - 1) * P) * r j ∈ W'
    rw [mul_assoc, normalized_factor c x i j hj hf]
    have hi : i ∈ (Finset.univ : Finset (Fin n)).erase j := by simp [Ne.symm hj]
    have hdim : ((Finset.univ.erase j).erase i).card + 1 = n - 1 := by
      rw [Finset.card_erase_of_mem hi]
      simp
      omega
    change (∏ k ∈ (Finset.univ.erase j).erase i, (1 + (c i - c k) • y)) ∈
      powerSpan (F := F) y (n - 1)
    rw [← hdim]
    exact prod_affine_mem_powerSpan _ (fun k => c i - c k) y
  have hAdd := e.add hA hB hW' hscale
  rw [sup_eq_right.mpr hbSub, sup_comm A W'] at hAdd
  have hy_le : y • W' ≤ W' ⊔ A := by
    refine (shift_powerSpan_le y (n - 1)).trans ((powerSpan_succ_le y _).trans ?_)
    exact sup_le_sup le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr haPow)
  have hAdd' : Eqv C (W' ⊔ (W' ⊔ A)) W' := by
    simpa only [← sup_assoc, sup_idem] using hAdd
  have hEq : Eqv C (W' ⊔ y • W') W' :=
    eqv_shrink e hW' (hW'.sup hA) (fg_scale hW' y) hy_le hAdd'
  have hWne : W' ≠ ⊥ := by
    intro hh
    have h1 : (1 : L) ∈ W' := by
      simpa using (pow_mem_powerSpan (F := F) (y := y) (k := 0) (d := n - 1) (by omega))
    simp [hh] at h1
  exact ⟨c i, W', hW', hWne, hEq⟩

private theorem ringOf_valuation (e : Evidence col C n) [Fintype F]
    (hn : 2 ≤ n) (hcard : n ≤ Fintype.card F)
    (hloc : ∀ a b : L, a ∈ ringOf e → b ∈ ringOf e → a + b = 1 →
      (a ≠ 0 ∧ a⁻¹ ∈ ringOf e) ∨ (b ≠ 0 ∧ b⁻¹ ∈ ringOf e)) :
    ∀ x : L, x ∈ ringOf e ∨ x⁻¹ ∈ ringOf e := by
  intro x
  by_cases h : ∃ c : F, x = algebraMap F L c
  · obtain ⟨c, rfl⟩ := h
    exact Or.inl (constant_mem_ringOf e c)
  · have hx : ∀ c : F, x ≠ algebraMap F L c := fun c eq => h ⟨c, eq⟩
    obtain ⟨c, hy⟩ := shifted_inverse_mem e hn hcard x hx
    let y := (x - algebraMap F L c)⁻¹
    have h1 : (x - algebraMap F L c) * y = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr (hx c))
    have hcy : algebraMap F L c * y ∈ ringOf e := (ringOf e).mul_mem (constant_mem_ringOf e c) hy
    have hxy : x * y ∈ ringOf e := by
      have heq : x * y = 1 + algebraMap F L c * y := by
        calc
          x * y = (x - algebraMap F L c) * y + algebraMap F L c * y := by ring
          _ = _ := by rw [h1]
      rw [heq]
      exact (ringOf e).add_mem (ringOf e).one_mem hcy
    have hsum : x * y + -(algebraMap F L c * y) = 1 := by
      calc
        _ = (x - algebraMap F L c) * y := by ring
        _ = 1 := h1
    rcases hloc _ _ hxy ((ringOf e).neg_mem hcy) hsum with ha | hb
    · right
      have hEq : y * (x * y)⁻¹ = x⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← mul_assoc, mul_inv_cancel₀ ha.1]
      rw [← hEq]
      exact (ringOf e).mul_mem hy ha.2
    · left
      have hEq : -(algebraMap F L c) * (-(algebraMap F L c * y))⁻¹ = y⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        calc
          y * (-(algebraMap F L c) * (-(algebraMap F L c * y))⁻¹) =
              (-(algebraMap F L c * y)) * (-(algebraMap F L c * y))⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hb.1
      have hyinv : y⁻¹ ∈ ringOf e :=
        hEq ▸ (ringOf e).mul_mem ((ringOf e).neg_mem (constant_mem_ringOf e c)) hb.2
      have hEq' : (x * y) * y⁻¹ = x := by
        rw [mul_assoc, mul_inv_cancel₀ (inv_ne_zero (sub_ne_zero.mpr (hx c))), mul_one]
      exact hEq' ▸ (ringOf e).mul_mem hxy hyinv

/-- Evidence gives a proper subring. The local-ring unit criterion makes it a
valuation ring in its ambient field. -/
theorem Evidence.buildRing (e : Evidence col C n) [Fintype F]
    (hn : 2 ≤ n) (hcard : n ≤ Fintype.card F)
    (hproper : ∃ x : L, x ≠ 0 ∧ col x ≠ col 1) :
    ∃ R : Subring L,
      (∀ x : L, x ∈ R ↔ ∃ s : Finset L, s.card < n ∧ span F (s : Set L) ≠ ⊥ ∧
        Eqv C (span F (s : Set L) ⊔ x • span F (s : Set L)) (span F (s : Set L))) ∧
      R ≠ ⊤ ∧ (∀ x : L, x ∈ R → x⁻¹ ∈ R → x ≠ 0 → col x = col 1) ∧
      ((∀ a b : L, a ∈ R → b ∈ R → a + b = 1 →
        (a ≠ 0 ∧ a⁻¹ ∈ R) ∨ (b ≠ 0 ∧ b⁻¹ ∈ R)) → ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) := by
  exact ⟨ringOf e, ringOf_mem e hproper, ringOf_proper e hproper,
    fun _ => ringOf_unit e, ringOf_valuation e hn hcard⟩

end D2

namespace D2
variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L]
variable {C : Submodule F L → Γ} {col : L → Γ} {n : ℕ}

/-- Every element stabilizing some nonzero finite-dimensional subspace belongs to the bounded-representation stabilizer subring. -/
theorem Evidence.all_stable (e : Evidence col C n)
    (hproper : ∃ x : L, x ≠ 0 ∧ col x ≠ col 1)
    (R : Subring L)
    (hr : ∀ x : L, x ∈ R ↔ ∃ s : Finset L, s.card < n ∧ span F (s : Set L) ≠ ⊥ ∧
       Eqv C (span F (s : Set L) ⊔ x • span F (s : Set L)) (span F (s : Set L)))
    {W : Submodule F L} (hW : W.FG) (hne : W ≠ ⊥) {x : L} (hstable : x • W ≤ W) :
    x ∈ R := by
  apply (hr x).mpr
  apply (ringOf_mem e hproper x).mp
  refine ⟨W,hW,hne,?_⟩
  change Eqv C (W ⊔ x • W) W
  rw [sup_eq_left.mpr hstable]
  exact eqv_refl _
end D2

