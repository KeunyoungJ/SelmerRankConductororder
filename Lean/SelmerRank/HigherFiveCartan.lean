import SelmerRank.HigherFiveBlocks
import SelmerRank.PfaffianLocalCartan

/-! Projective integrality of both factors of a character-one
transformation between integral models of discriminant order at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "k" => LocalResidue v
local notation "V" => localValuation v
local instance fiveCartanChar : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem five_cartan_entries (x y : Fin 50 → F) (p q : Fin 5 → ℤ)
    (hx : localVectorIntegral v x) (hy : localVectorIntegral v y)
    (he : pfaffianVectorTransform x (localIntegerCartanDiagonal v p)
      (localIntegerCartanDiagonal v q) = y) :
    fiveEntryBound v x p q ∧ fiveEntryBound v y (-p) (-q) := by
  have h (r i j : Fin 5) :
      V (pfaffianCoordinateMatrices y r i j) =
        WithZero.exp (-(p r + q i + q j)) * V (pfaffianCoordinateMatrices x r i j) := by
    rw [←he,pfaffianVectorTransform_tensor,localIntegerCartanDiagonal,localIntegerCartanDiagonal,
      matrixSpanTransform_diagonal,map_mul,map_mul,map_mul,localUniformizerIntPow_value,
      localUniformizerIntPow_value,localUniformizerIntPow_value,←WithZero.exp_add,←WithZero.exp_add]
    congr 2
    ring
  constructor
  · intro r i j
    have hu := pfaffianTensor_localIntegral v y hy r i j
    rw [h,mul_comm,←le_div_iff₀ WithZero.exp_pos,←WithZero.exp_zero,←WithZero.exp_sub,
      zero_sub,neg_neg] at hu
    exact hu
  · intro r i j
    rw [h,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,show -p r + -q i + -q j = -(p r + q i + q j) by ring]
    exact mul_le_of_le_one_right (zero_le) (pfaffianTensor_localIntegral v x hx r i j)

theorem five_low_transfer (x y : Fin 50 → O)
    (h : V (↑(pfaffianDiscriminant y) : F) = V (↑(pfaffianDiscriminant x) : F))
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1) :
    pfaffianDiscriminant y ≠ 0 ∧ localNatOrder v (pfaffianDiscriminant y) ≤ 1 := by
  constructor
  · intro hz
    rw [hz,ZeroMemClass.coe_zero,map_zero,eq_comm,(localValuation v).zero_iff] at h
    exact hn (Subtype.ext h)
  · unfold localNatOrder
    rw [h]
    exact ho


theorem five_low_diagonal (hInv : FisherPfaffianRelativeInvariantInput) (h₂ : (2:k) ≠ 0)
    (x : Fin 50 → O) (hn : pfaffianDiscriminant x ≠ 0)
    (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (p q : Fin 5 → ℤ) (hp : Monotone p) (hq : Monotone q)
    (hd : (∑ i, p i) + 2 * (∑ i, q i) = 0)
    (hi : localVectorIntegral v (pfaffianVectorTransform ((O).subtype ∘ x)
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q))) :
    (∀ i, p i = p 0) ∧ (∀ i, q i = q 0) := by
  let g := localIntegerCartanDiagonal v p
  let h := localIntegerCartanDiagonal v q
  let y : Fin 50 → O := fun i => ⟨_,hi i⟩
  have he : V (↑(pfaffianDiscriminant y) : F) = V (↑(pfaffianDiscriminant x) : F) := by
    rw [show (↑(pfaffianDiscriminant y) : F) = _ from pfaffianDiscriminant_map y (O).subtype,
      show (↑(pfaffianDiscriminant x) : F) = _ from pfaffianDiscriminant_map x (O).subtype]
    change V (pfaffianDiscriminant (pfaffianVectorTransform ((O).subtype ∘ x) g h)) = _
    have hg : g.det ≠ 0 := by
      rw [show g = localIntegerCartanDiagonal v p from rfl,localIntegerCartanDiagonal,det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => localUniformizerIntPow_ne_zero v _)
    have hh : h.det ≠ 0 := by
      rw [show h = localIntegerCartanDiagonal v q from rfl,localIntegerCartanDiagonal,det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => localUniformizerIntPow_ne_zero v _)
    rw [hInv F _ _ _ hg hh,map_mul,map_pow,map_mul,map_pow,
      show V g.det = _ from localIntegerCartanDiagonal_det v p,
      show V h.det = _ from localIntegerCartanDiagonal_det v q,←WithZero.exp_nsmul,
      nsmul_eq_mul,←WithZero.exp_add,show -(∑ i, p i) + (2:ℕ) * (-(∑ i, q i)) = 0 by
        push_cast
        omega,WithZero.exp_zero,one_pow,one_mul]
    rfl
  obtain ⟨hn',ho'⟩ := five_low_transfer v x y he hn ho
  obtain ⟨hx,hy⟩ := five_cartan_entries v ((O).subtype ∘ x) ((O).subtype ∘ y) p q
    (fun i => (x i).property) (fun i => (y i).property) rfl
  exact five_cartan_lists v hInv h₂ x y hn ho hn' ho' p q hp hq hd hx hy

theorem five_cartan_scalar (p : Fin 5 → ℤ) (hp : ∀ i, p i = p 0)
    (U V' : Matrix (Fin 5) (Fin 5) F) (hU : localGL v U) (hV : localGL v V') :
    localProjectiveMatrixRel v 1 (U * localIntegerCartanDiagonal v p * V') := by
  have e : localIntegerCartanDiagonal v p = localUniformizerIntPow v (p 0) • (1 : Matrix (Fin 5) (Fin 5) F) := by
    ext i j
    simp [localIntegerCartanDiagonal,one_apply,diagonal_apply,hp]
  refine ⟨_,localUniformizerIntPow_ne_zero v (p 0),U*V',localGL_mul v hU hV,?_⟩
  rw [e,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]


theorem low_pfaffian_projective (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:k) ≠ 0) (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (g h : Matrix (Fin 5) (Fin 5) F) (hd : g.det * h.det^2 = 1)
    (hi : localVectorIntegral v (pfaffianVectorTransform ((O).subtype ∘ x) g h)) :
    localProjectiveMatrixRel v 1 g ∧ localProjectiveMatrixRel v 1 h := by
  have hg : g.det ≠ 0 := left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hh : h.det ≠ 0 := fun e => by rw [e,zero_pow (by decide),mul_zero] at hd; exact zero_ne_one hd
  obtain ⟨p,hp,U,A,hU,hA,rfl⟩ := localMatrix_integer_cartan v g hg
  obtain ⟨q,hq,W,B,hW,hB,rfl⟩ := localMatrix_integer_cartan v h hh
  have hsum : (∑ i,p i) + 2 * (∑ i,q i) = 0 := by
    simpa using localIntegerCartan_det_constraint v p q U A W B hU hA hW hB hd
  let b : Fin 50 → O := fun i => ⟨_,pfaffianVectorTransform_localIntegral v _
    (fun j => (x j).property) U W hU hW i⟩
  have he : V (↑(pfaffianDiscriminant b) : F) = V (↑(pfaffianDiscriminant x) : F) := by
    rw [show (↑(pfaffianDiscriminant b) : F) = _ from pfaffianDiscriminant_map b (O).subtype,
      show (↑(pfaffianDiscriminant x) : F) = _ from pfaffianDiscriminant_map x (O).subtype]
    change V (pfaffianDiscriminant (pfaffianVectorTransform ((O).subtype ∘ x) U W)) = _
    rw [hInv F _ _ _ (localGL_det_ne_zero v hU) (localGL_det_ne_zero v hW),
      map_mul,map_pow,map_mul,map_pow,hU.2,hW.2,one_pow,mul_one,one_pow,one_mul]
    rfl
  obtain ⟨hb,hbo⟩ := five_low_transfer v x b he hn ho
  have hdiag : localVectorIntegral v (pfaffianVectorTransform ((O).subtype ∘ b)
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q)) := by
    apply (pfaffianVectorTransform_localIntegral_iff v _ A B hA hB).mp
    change localVectorIntegral v (pfaffianVectorTransform (pfaffianVectorTransform
      (pfaffianVectorTransform ((O).subtype ∘ x) U W)
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q)) A B)
    rw [pfaffianVectorTransform_mul,pfaffianVectorTransform_mul,←mul_assoc U,←mul_assoc W]
    exact hi
  obtain ⟨hp',hq'⟩ := five_low_diagonal v hInv h₂ b hb hbo p q hp hq hsum hdiag
  exact ⟨five_cartan_scalar v p hp' U A hU hA, five_cartan_scalar v q hq' W B hW hB⟩

end SelmerRank.HigherRecord
