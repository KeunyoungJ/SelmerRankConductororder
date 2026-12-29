import SelmerRank.HigherKramerDerivativeTrace
import SelmerRank.HigherKramerOddNormUpper
import SelmerRank.HigherKramerOddUnramifiedBit
import SelmerRank.HigherKramerUnramifiedBit
import SelmerRank.HigherKramerTorsion

/-! For a unique rational two-torsion point of odd derivative
order, the unramified norm index equals two. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerOddDerivativeDirectChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_derivative_direct (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] (hd : W.Δ ≠ 0)
    (r : F) (hr : shortRhs W r = 0)
    (hD : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄))
    (hC : ¬ (2:ℤ) ∣ completionOrder v (3*r^2+W.a₄)) :
    quadraticNormDimension (finiteUnitsMap v d) h W = 1 := by
  let S := {x : F // x^3+W.a₄*x+W.a₆ = 0}
  have hs (x : S) : x.val = r := by
    by_contra hx
    have h₁ : x.val^2+x.val*r+r^2+W.a₄ = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
      rw [mul_zero]
      have hh := x.property
      unfold shortRhs at hr
      linear_combination hh - hr
    have he' : -3*r^2-4*W.a₄ = (2*x.val+r)^2 := by linear_combination -4*h₁
    rw [he',completionOrder,map_pow,WithZero.log_pow,nsmul_eq_mul] at hD
    omega
  let : Unique S := ⟨⟨⟨r,hr⟩⟩,fun x => Subtype.ext (hs x)⟩
  have hc : Nat.card {P : W.toAffine.Point // 2 • P = 0} = 2 := by
    have hw : W = ⟨0,0,0,W.a₄,W.a₆⟩ := by
      ext1
      · exact W.a₁_of_isShortNF
      · exact W.a₂_of_isShortNF
      · exact W.a₃_of_isShortNF
      · rfl
      · rfl
    rw [hw] at hd
    simp only [two_nsmul]
    rw [hw,kramer_residue_card _ _ (by norm_num) hd]
    change Nat.card (Option S) = 2
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_unique]
  have hn : 3*r^2+W.a₄ ≠ 0 := by
    intro h'
    rw [h',completionOrder,map_zero,WithZero.log_zero,neg_zero] at hC
    exact hC (dvd_zero _)
  have hr' : W.toAffine.Nonsingular r 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [Affine.equation_iff]
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using hr.symm
  let V := (ellipticNorm (L:=QuadraticField (finiteUnitsMap v d) h) W).range
  have ht : (QuotientAddGroup.mk (.some r 0 hr') : W.toAffine.Point ⧸ V) ≠ 0 := by
    intro e
    obtain ⟨Q,hq⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
    have hu := (normBit_eq_zero _ _).mpr (kramer_derivative_norm _ h W r hr hr' hn Q hq)
    rw [kramer_odd_unramified_bit v hv d he,kramer_odd_uniformizer v hv d he h,
      mul_one,Units.val_mk0] at hu
    exact hC ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu)
  have hcard := kramer_finite_card v _ h W hd
  have hu := (kramer_odd_norm_upper v hv _ h W hd).trans_eq hc
  let : Finite (W.toAffine.Point ⧸ V) := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ (by decide)))
  have hl : 2 ≤ Nat.card (W.toAffine.Point ⧸ V) := by
    let f : Fin 2 → W.toAffine.Point ⧸ V := ![0,QuotientAddGroup.mk (.some r 0 hr')]
    have hi : Function.Injective f := by
      intro a b h'
      fin_cases a <;> fin_cases b <;> simp [f] at h' ⊢
      · exact (ht h'.symm).elim
      · exact (ht ((QuotientAddGroup.eq_zero_iff _).mpr h')).elim
    exact (Nat.card_fin 2).symm.trans_le (Nat.card_le_card_of_injective f hi)
  exact quadratic_dimension_of_card _ h W 1 (le_antisymm hu hl)

end SelmerRank.HigherRecord


