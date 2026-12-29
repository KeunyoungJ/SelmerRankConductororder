import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Two-sided diagonal reduction over an arbitrary valuation subring.
Only the largest entry at each step is used, so the value group need
not be discrete. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (O : ValuationSubring L)
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def ValuationCartan (A : Matrix n n L) : Prop :=
  ∃ U V : Matrix n n O, IsUnit U.det ∧ IsUnit V.det ∧
    ∃ d : n → L, A = U.map (algebraMap O L) * diagonal d * V.map (algebraMap O L)

theorem valuation_cartan_reindex (A : Matrix n n L) (e f : m ≃ n)
    (h : ValuationCartan O A) : ValuationCartan O (A.submatrix e f) := by
  obtain ⟨U,V,hU,hV,d,he⟩ := h
  refine ⟨U.submatrix e e,V.submatrix e f,?_,?_,d ∘ e,?_⟩
  · rw [det_submatrix_equiv_self]
    exact hU
  · apply IsUnit.of_mul_eq_one (V⁻¹.submatrix f e).det
    rw [←det_mul,submatrix_mul_equiv,Matrix.mul_nonsing_inv _ hV,submatrix_one_equiv,det_one]
  · rw [he,←submatrix_diagonal_equiv,←submatrix_map,←submatrix_map,
      submatrix_mul_equiv,submatrix_mul_equiv]

theorem valuation_cartan_unindex (A : Matrix n n L) (e f : m ≃ n)
    (h : ValuationCartan O (A.submatrix e f)) : ValuationCartan O A := by
  simpa using valuation_cartan_reindex O _ e.symm f.symm h

theorem valuation_cartan_zero : ValuationCartan O (0 : Matrix n n L) :=
  ⟨1,1,by simp,by simp,0,by simp⟩


theorem valuation_cartan_block (A : Matrix n n L) (B : Matrix n Unit L)
    (C : Matrix Unit n L) (d : L)
    (hb : ∀ i, O.valuation (B i ()) ≤ O.valuation d)
    (hc : ∀ i, O.valuation (C () i) ≤ O.valuation d)
    (ih : ∀ T : Matrix n n L, ValuationCartan O T) :
    ValuationCartan O (fromBlocks A B C (diagonal (fun _ : Unit => d))) := by
  let t := diagonal (fun _ : Unit => d)
  let ι := algebraMap O L
  choose b hb' using fun i => (O.valuation_le_iff _ _).mp (hb i)
  choose c hc' using fun i => (O.valuation_le_iff _ _).mp (hc i)
  let B' : Matrix n Unit O := Matrix.of fun i _ => b i
  let C' : Matrix Unit n O := Matrix.of fun _ i => c i
  have hB : B'.map ι * t = B := by
    ext i j
    rw [mul_diagonal]
    exact hb' i
  have hC : t * C'.map ι = C := by
    ext i j
    rw [diagonal_mul,mul_comm]
    exact hc' j
  obtain ⟨U,V,hU,hV,w,he⟩ := ih (A - B'.map ι * C)
  refine ⟨fromBlocks U B' 0 1,fromBlocks V 0 C' 1,?_,?_,Sum.elim w (fun _ => d),?_⟩
  · rw [det_fromBlocks_zero₂₁,det_one,mul_one]
    exact hU
  · rw [det_fromBlocks_zero₁₂,det_one,mul_one]
    exact hV
  · rw [←fromBlocks_diagonal,fromBlocks_map,fromBlocks_map,fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.map_zero _ (map_zero (algebraMap O L)),Matrix.map_one _ (map_zero (algebraMap O L)) (map_one (algebraMap O L)),
      Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add]
    rw [show diagonal (fun _ : Unit => d) = t from rfl,he.symm,Matrix.mul_assoc (B'.map ι) t (C'.map ι),hC,sub_add_cancel,hB]


theorem valuation_cartan_step (A : Matrix (n ⊕ Unit) (n ⊕ Unit) L)
    (h : ∀ i j, O.valuation (A i j) ≤ O.valuation (A (.inr ()) (.inr ())))
    (ih : ∀ T : Matrix n n L, ValuationCartan O T) : ValuationCartan O A := by
  let d := A (.inr ()) (.inr ())
  have he : diagonal (fun _ : Unit => d) = A.toBlocks₂₂ := by
    ext i j
    cases i
    cases j
    rw [diagonal_apply_eq]
    rfl
  rw [←fromBlocks_toBlocks A,←he]
  exact valuation_cartan_block O _ _ _ _ (fun i => h (.inl i) (.inr ()))
    (fun i => h (.inr ()) (.inl i)) ih

theorem valuation_cartan_aux (r : ℕ) (n : Type) [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = r) (A : Matrix n n L) : ValuationCartan O A := by
  induction r generalizing n with
  | zero =>
    let : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
    have he : A = 0 := by ext i; exact isEmptyElim i
    rw [he]
    exact valuation_cartan_zero O
  | succ r ih =>
    let e : Fin r ⊕ Unit ≃ n := Fintype.equivOfCardEq (by simp [hn])
    have hne : (Finset.univ : Finset (n × n)).Nonempty :=
      ⟨(e (.inr ()),e (.inr ())),Finset.mem_univ _⟩
    obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image _ (fun p => O.valuation (A p.1 p.2)) hne
    let u := e.trans (Equiv.swap (e (.inr ())) i)
    let v := e.trans (Equiv.swap (e (.inr ())) j)
    apply valuation_cartan_unindex O A u v
    apply valuation_cartan_step
    · intro a b
      simpa [u,v] using h (u a,v b) (Finset.mem_univ _)
    · exact ih (Fin r) (Fintype.card_fin r)

theorem valuation_cartan (A : Matrix n n L) : ValuationCartan O A :=
  valuation_cartan_aux O _ _ rfl A


theorem valuation_cartan_units (A : Matrix n n L) (h : A.det ≠ 0) :
    ∃ U V : Matrix n n O, IsUnit U.det ∧ IsUnit V.det ∧
      ∃ d : n → Lˣ, A = U.map (algebraMap O L) * diagonal (fun i => (d i).val) * V.map (algebraMap O L) := by
  obtain ⟨U,V,hU,hV,d,he⟩ := valuation_cartan O A
  have hd : ∀ i, d i ≠ 0 := by
    rw [he,det_mul,det_mul,det_diagonal] at h
    exact fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h)) i (Finset.mem_univ _)
  exact ⟨U,V,hU,hV,fun i => Units.mk0 _ (hd i),he⟩

end SelmerRank.HigherRecord
