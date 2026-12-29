import SelmerRank.HigherKramerNormPoint
import SelmerRank.HigherKramerOddNormFull
import SelmerRank.HigherKramerOddUnramifiedBit
import SelmerRank.HigherKramerUnramifiedBit

/-! An odd distance to another rational root obstructs a
two-torsion point from being an unramified norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerOddThreeRootsChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_torsion_non_norm (d : Kˣ) (he : ordPrime K v d = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) (hv : (2:LocalResidue v) ≠ 0)
    (W : WeierstrassCurve F) [W.IsShortNF] (x y : F) (hx : W.toAffine.Nonsingular x 0)
    (hy : shortRhs W y = 0) (hxy : ¬ (2:ℤ) ∣ completionOrder v (x-y)) :
    Affine.Point.some x 0 hx ∉ (ellipticNorm (L:=QuadraticField (finiteUnitsMap v d) h) W).range := by
  have hd : x ≠ y := by
    intro he'
    rw [he',sub_self,completionOrder,map_zero,WithZero.log_zero,neg_zero] at hxy
    exact hxy (dvd_zero _)
  rintro ⟨P,hP⟩
  have hn := (normBit_eq_zero _ _).mpr (kramer_norm_point _ h W y hy x 0 hx hd P hP)
  rw [kramer_odd_unramified_bit v hv d he,kramer_odd_uniformizer v hv d he h,mul_one,Units.val_mk0] at hn
  exact hxy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn)

theorem kramer_odd_three_roots (d : Kˣ) (he : ordPrime K v d = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) (hv : (2:LocalResidue v) ≠ 0)
    (W : WeierstrassCurve F) [W.IsShortNF] (hd : W.Δ ≠ 0)
    (x y z : F) (hx : shortRhs W x = 0) (hy : shortRhs W y = 0) (hz : shortRhs W z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : ¬ (2:ℤ) ∣ completionOrder v (x-z))
    (h₂ : ¬ (2:ℤ) ∣ completionOrder v (y-z)) :
    quadraticNormDimension (finiteUnitsMap v d) h W = 2 := by
  have hn (u : F) (hu : shortRhs W u = 0) : W.toAffine.Nonsingular u 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [Affine.equation_iff]
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using hu.symm
  have hr : x+y+z = 0 := by
    have hm (a b : F) (ha : shortRhs W a = 0) (hb : shortRhs W b = 0) (he' : a ≠ b) :
        a^2+a*b+b^2+W.a₄ = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr he')
      rw [mul_zero]
      unfold shortRhs at ha hb
      linear_combination ha - hb
    exact (mul_eq_zero.mp (show (y-z)*(x+y+z) = 0 by
      linear_combination hm x y hx hy hxy - hm x z hx hz hxz)).resolve_left (sub_ne_zero.mpr hyz)
  have h₃ : ¬ (2:ℤ) ∣ completionOrder v (z-x) := by
    rw [show z-x = -(x-z) by ring,completionOrder,(localValuation v).map_neg]
    exact h₁
  apply kramer_odd_norm_full v hv _ h W hd (.some x 0 (hn x hx)) (.some y 0 (hn y hy))
    (kramer_odd_torsion_non_norm v d he h hv W x z _ hz h₁)
    (kramer_odd_torsion_non_norm v d he h hv W y z _ hz h₂)
  obtain ⟨_,hh⟩ := shortPoint_add_formula W x 0 y 0 (hn x hx) (hn y hy) hxy
  rw [hh,show Affine.Point.some _ _ _ = Affine.Point.some z 0 (hn z hz) from
    (Affine.Point.some.injEq ..).mpr ⟨by simp; linear_combination -hr,by simp⟩]
  exact kramer_odd_torsion_non_norm v d he h hv W z x _ hx h₃

end SelmerRank.HigherRecord


