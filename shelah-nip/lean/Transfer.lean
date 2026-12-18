import Patterns
open FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
namespace D2
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace Coordinates
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}
variable (b : Module.Basis (Fin d) K L) {I J : Type*}

def TD (f : (I → K) → L) : Prop :=
  ∀ i, (Set.univ : Set K).TermDefinable ring fun v => b.repr (f v) i

variable {b}
theorem TD.const (x : L) : TD b (fun _ : I → K => x) :=
  fun _ => ring_term_const (Set.mem_univ _)

theorem TD.comp {f : (I → K) → L} (h : TD b f) (s : I → J) :
    TD b (fun w : J → K => f (w ∘ s)) :=
  fun j => ring_term_comp_index s (h j)

theorem TD.add {f g : (I → K) → L} (h : TD b f) (k : TD b g) :
    TD b (fun w => f w + g w) := by
  intro i
  simp only [map_add,Finsupp.add_apply]
  exact ring_term_add (h i) (k i)

theorem TD.neg {f : (I → K) → L} (h : TD b f) : TD b (fun w => -f w) := by
  intro i
  simp only [map_neg,Finsupp.neg_apply]
  exact ring_term_neg (h i)

theorem coord_prod (x y : L) (i : Fin d) :
    b.repr (x*y) i =
      ∑ j, ∑ k, (b.repr x j * b.repr y k) * b.repr (b j * b k) i := by
  have e : x*y = ∑ j, ∑ k, (b.repr x j * b.repr y k) • (b j * b k) := by
    calc
      _ = (∑ j, b.repr x j • b j) * (∑ k, b.repr y k • b k) := by
        rw [b.sum_repr x, b.sum_repr y]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [e]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem TD.mul {f g : (I → K) → L} (h : TD b f) (k : TD b g) :
    TD b (fun w => f w * g w) := by
  intro i
  conv => arg 3; ext v; rw [coord_prod]
  exact ring_term_sum _ fun j _ => ring_term_sum _ fun l _ =>
    ring_term_mul (ring_term_mul (h j) (k l)) (ring_term_const (Set.mem_univ _))

theorem TD.eq {f g : (I → K) → L} (h : TD b f) (k : TD b g) :
    (Set.univ : Set K).Definable ring {v | f v = g v} := by
  have a : {v | f v = g v} = ⋂ i, {v | b.repr (f v) i = b.repr (g v) i} := by
    ext v
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun e i => by rw [e],fun h => b.repr.injective (Finsupp.ext h)⟩
  rw [a]
  exact Set.definable_iInter_of_finite (fun i => ring_eq_definable (h i) (k i))

theorem term (t : ring.Term J) (v : (I → K) → J → L)
    (hv : ∀ j, TD b (fun x => v x j)) : TD b (fun x => t.realize (v x)) := by
  induction t with
  | var i => exact hv i
  | @func k f t ih =>
    change ringFunc k at f
    cases f with
    | zero => exact TD.const 0
    | one => exact TD.const 1
    | neg => exact (ih 0).neg
    | mul => exact (ih 0).mul (ih 1)
    | add => exact (ih 0).add (ih 1)

def read (b : Module.Basis (Fin d) K L) (v : Fin d → K) : L := b.equivFun.symm v

theorem read_td (s : Fin d → I) : TD b (fun x : I → K => read b (x ∘ s)) := by
  intro i
  change (Set.univ : Set K).TermDefinable ring fun x : I → K =>
    b.equivFun (b.equivFun.symm (x ∘ s)) i
  simp only [LinearEquiv.apply_symm_apply,Function.comp_apply]
  exact ring_term_var _


/-- Each quantifier over L translates into d quantifiers over coordinates in K. -/
theorem trans {m : ℕ} (φ : ring.BoundedFormula J m)
    (v : (I → K) → J → L) (w : (I → K) → Fin m → L)
    (hv : ∀ j, TD b (fun x => v x j)) (hw : ∀ i, TD b (fun x => w x i)) :
    (Set.univ : Set K).Definable ring {x | φ.Realize (v x) (w x)} := by
  induction φ generalizing I with
  | falsum => exact Set.definable_empty
  | equal t t' =>
    have p : ∀ j, TD b (fun x => Sum.elim (v x) (w x) j) := by
      rintro (i|i)
      · exact hv i
      · exact hw i
    exact (term t _ p).eq (term t' _ p)
  | rel f _ => nomatch f
  | imp φ ψ ih jh =>
    exact (ih v w hv hw).himp (jh v w hv hw)
  | @all m φ ih =>
    let V (x : I ⊕ Fin d → K) := v (x ∘ Sum.inl)
    let W (x : I ⊕ Fin d → K) : Fin (m+1) → L :=
      Fin.snoc (w (x ∘ Sum.inl)) (read b (x ∘ Sum.inr))
    have hV (j : J) : TD b (fun x => V x j) := (hv j).comp Sum.inl
    have hW (i : Fin (m+1)) : TD b (fun x => W x i) := by
      induction i using Fin.lastCases with
      | last =>
        simp only [W, Fin.snoc_last]
        exact read_td Sum.inr
      | cast i =>
        simp only [W, Fin.snoc_castSucc]
        exact (hw i).comp Sum.inl
    convert (ih V W hV hW).forall_of_finite using 1
    ext x
    rw [Set.mem_ofPred_eq,BoundedFormula.Realize,Set.mem_ofPred_eq]
    refine ⟨fun e u => e (read b u),?_⟩
    intro e z
    obtain ⟨u,rfl⟩ := b.equivFun.symm.surjective z
    exact e u

theorem definable {s : Set (J → L)} (hs : (Set.univ : Set L).Definable ring s)
    (v : (I → K) → J → L) (hv : ∀ j, TD b (fun x => v x j)) :
    (Set.univ : Set K).Definable ring {x | v x ∈ s} := by
  rw [Set.definable_iff_exists_formula_sum] at hs
  obtain ⟨φ,rfl⟩ := hs
  exact trans (b:=b) φ (fun x => Sum.elim Subtype.val (v x))
    (fun _ i => Fin.elim0 i) (by rintro (j|j); exact TD.const j.val; exact hv j)
    (fun i => Fin.elim0 i)

end Coordinates


open Coordinates

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem RingNIP.extension (h : RingNIP K) : RingNIP L := by
  intro I J _ _ X hx
  let d := Module.finrank K L
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  let embed : (I ⊕ J) → Fin d → (I × Fin d ⊕ J × Fin d) :=
    Sum.elim (fun i k => .inl (i,k)) (fun j k => .inr (j,k))
  let readXY (x : I × Fin d ⊕ J × Fin d → K) (u : I ⊕ J) :=
    read b (x ∘ embed u)
  have hd := definable (b:=b) hx readXY (fun u => read_td (embed u))
  obtain ⟨k,hk,hn⟩ := h (I × Fin d) (J × Fin d) _ hd
  refine ⟨k,hk,?_⟩
  rintro ⟨y,u,hp⟩
  let y' (j : Fin k) (r : J × Fin d) := b.equivFun (y j r.1) r.2
  let u' (S : Set (Fin k)) (r : I × Fin d) := b.equivFun (u S r.1) r.2
  apply hn
  refine ⟨y',u',fun S i => ?_⟩
  have he : readXY (Sum.elim (u' S) (y' i)) = Sum.elim (u S) (y i) := by
    funext v
    cases v with
    | inl a => exact b.equivFun.symm_apply_apply (u S a)
    | inr a => exact b.equivFun.symm_apply_apply (y i a)
  change readXY _ ∈ X ↔ _
  rw [he]
  exact hp S i

theorem restrict_def (R : Subring L)
    (hr : (Set.univ : Set L).Definable₁ ring (R : Set L)) :
    (Set.univ : Set K).Definable₁ ring (R.comap (algebraMap K L) : Set K) := by
  let b := Module.finBasis K L
  let f (v : Fin 1 → K) (i : Fin 1) := algebraMap K L (v i)
  have hf (i : Fin 1) : TD b (fun x => f x i) := by
    intro j
    have he (x : K) : b.repr (algebraMap K L x) j = x * b.repr (1:L) j := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply,smul_eq_mul]
    simp only [f,he]
    exact ring_term_mul (ring_term_var _) (ring_term_const (Set.mem_univ _))
  exact definable hr f hf

end D2
#print axioms D2.RingNIP.extension
#print axioms D2.restrict_def
