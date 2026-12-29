import SelmerRank.CubicCartanMiddle

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

theorem cubicCartan_complement (k : Fin 3 → ℕ) (h0 : k 0 = 0) (h12 : k 1 ≤ k 2) :
    ∃ P : Matrix (Fin 3) (Fin 3) (LocalField v), localGL v P ∧
      localCartanDiagonal v k * P * localCartanDiagonal v ![0,k 2 - k 1,k 2] =
        localUniformizerPow v (k 2) • P := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let w : Fin 3 → ℕ := ![0,k 2 - k 1,k 2]
  have hs (i : Fin 3) : k i + (w ∘ σ) i = k 2 := by
    fin_cases i <;> simp [w,σ,Equiv.swap_apply_def,h0,h12]
  have hd : localCartanDiagonal v k * localCartanDiagonal v (w ∘ σ) =
      localUniformizerPow v (k 2) • (1 : Matrix (Fin 3) (Fin 3) (LocalField v)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [localCartanDiagonal,Matrix.diagonal_mul,localCartanDiagonal,Matrix.diagonal_apply_eq,
        ←localUniformizerPow_add,hs,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    · simp [localCartanDiagonal,hij]
  refine ⟨σ.permMatrix (LocalField v),localGL_permutation v σ,?_⟩
  rw [Matrix.mul_assoc,localCartanDiagonal_permute v w σ,←Matrix.mul_assoc,hd,
    Matrix.smul_mul,Matrix.one_mul]

/-- Applying the middle bound to the inverse Cartan change also
bounds twice the second gap. In particular the total spread is at
most the discriminant order. -/
theorem cubicCartan_spread_le_order (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v ≠ 0)
    (k : Fin 3 → ℕ) (h0 : k 0 = 0) (h12 : k 1 ≤ k 2)
    (hg : (f.transform (localCartanDiagonal v k)).IsLocalIntegral v) :
    k 2 ≤ 2*(localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))/2) := by
  obtain ⟨P,hP,hrev⟩ := cubicCartan_complement v k h0 h12
  let M := localCartanDiagonal v k * P
  have hM : M.det ≠ 0 := by
    rw [show M = localCartanDiagonal v k * P from rfl,Matrix.det_mul]
    apply mul_ne_zero _ (localGL_det_ne_zero v hP)
    rw [localCartanDiagonal,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => localUniformizerPow_nonzero v (k i))
  have hh : (f.transform M).IsLocalIntegral v := by
    unfold M
    rw [←TernaryCubic.transform_mul]
    exact TernaryCubic.transform_localGL_integral v _ hg P hP
  have hw : ((f.transform M).transform (localCartanDiagonal v ![0,k 2-k 1,k 2])).IsLocalIntegral v := by
    have he : localUniformizerPow v (k 2) • P =
        (localUniformizerPow v (k 2) • (1 : Matrix (Fin 3) (Fin 3) (LocalField v))) * P := by
      rw [Matrix.smul_mul,Matrix.one_mul]
    unfold M
    rw [TernaryCubic.transform_mul,hrev,he,←TernaryCubic.transform_mul,
      TernaryCubic.transform_scalar _ _ (localUniformizerPow_nonzero v _)]
    exact f.transform_localGL_integral v hf P hP
  have he : ternaryCubicDiscriminant ((f.transform M).localIntegralCoeffs v hh) =
      ternaryCubicDiscriminant (f.localIntegralCoeffs v hf) := by
    apply Subtype.ext
    rw [TernaryCubic.localIntegralDiscriminant_map,TernaryCubic.localIntegralDiscriminant_map,hInv f M hM]
  have hleft := cubicCartan_middle_twice v f hf hd k h0 h12 hg
  have hright := cubicCartan_middle_twice v _ hh ((hInv f M hM).trans_ne hd)
    ![0,k 2-k 1,k 2] rfl (Nat.sub_le _ _) hw
  rw [he] at hright
  change 2*(k 2-k 1) ≤ _ at hright
  omega

end SelmerRank
