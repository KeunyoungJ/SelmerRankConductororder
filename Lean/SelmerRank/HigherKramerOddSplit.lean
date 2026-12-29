import SelmerRank.HigherKramerNearUnit
import SelmerRank.HigherKramerOddNonNorm
import SelmerRank.HigherKramerNormUpper

/-! For three rational roots and a close pair at a tame prime,
a ramified quadratic norm misses at least one rational point. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddSplitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_split (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ¬ (2:ℤ) ∣ ordPrime K v d) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r s t : F) (hr : shortRhs W r = 0) (hs : shortRhs W s = 0)
    (hb : w (s-r) = 1) (hu : w (s-t) < 1) (he' : r+s+t = 0) :
    quadraticNormDimension (finiteUnitsMap v d) h W ≠ 0 := by
  let L := QuadraticField (finiteUnitsMap v d) h
  let N := ellipticNorm (L:=L) W
  have hnr (P : W.toAffine.Point) (hp : P ∉ N.range) :
      quadraticNormDimension (finiteUnitsMap v d) h W ≠ 0 := by
    intro e
    have hh := kramer_finite_card v _ h W W.Δ'.ne_zero
    rw [e,pow_zero] at hh
    let : Subsingleton (quadraticNormQuotient (finiteUnitsMap v d) h W) :=
      (Nat.card_eq_one_iff_unique.mp hh).1
    exact hp ((QuotientAddGroup.eq_zero_iff P).mp (Subsingleton.elim _ _))
  have hx : s ≠ r := fun e => (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero) (sub_eq_zero.mpr e)
  have hl (x y : F) (he : shortRhs W x = 0) (ha : shortRhs W y = 0) (hxy : x ≠ y) :
      x^2+x*y+y^2+W.a₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_zero]
    unfold shortRhs at he ha
    linear_combination he - ha
  have hf (x : F) : shortRhs W x = (x-r)*(x-s)*(x-t) := by
    unfold shortRhs at hr ⊢
    have hh := hl s r hs hr hx
    linear_combination hr + (x-r)*hh + (x-r)*(x-s)*he'
  have hpoint (x y : F) (hy : y^2 = shortRhs W x) : W.toAffine.Nonsingular x y := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [shortRhs] using hy
  by_cases ha : ∃ z : F, z^2 = s-r
  · obtain ⟨z,hz⟩ := ha
    obtain ⟨u,hu',hu''⟩ := kramer_nonsquare_difference v hv _ hb z hz
    obtain ⟨_,m,_,hm⟩ := kramer_near_unit v hv _ _ hu' hu
    let x := r+u^2
    let y := u*(u^2-(s-r))*m
    have h₁ : x-s = u^2-(s-r) := by unfold x; ring
    have h₂ : x-t = (u^2-(s-r))*m^2 := by rw [←hm]; unfold x; ring
    have hxy : y^2 = shortRhs W x := by
      rw [hf,h₁,h₂,show x-r = u^2 by unfold x; ring]
      unfold y
      ring
    have hp := kramer_odd_non_norm v hv d he h W s hs x y (hpoint x y hxy)
      (h₁.symm ▸ hu') (by rw [h₁]; exact hu'')
    exact hnr _ hp
  push Not at ha
  have hS := hpoint s 0 (by rw [hs]; simp)
  exact hnr _ (kramer_odd_non_norm v hv d he h W r hr s 0 hS hb ha)

end SelmerRank.HigherRecord

