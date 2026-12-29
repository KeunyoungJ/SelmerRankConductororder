import SelmerRank.HigherKramerOddHensel
import SelmerRank.HigherReductionIntegral
import SelmerRank.ShortPointCoordinates

/-! The kernel of reduction of a short model is two-divisible
at all odd residue characteristics. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "L" => LocalField v
local instance kramerOddHalvingChar (w : FinitePrime K) : CharZero (LocalField w) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (W : WeierstrassCurve (LocalIntegers v)) [W.IsElliptic] [W.IsShortNF]
local notation "E" => W.map (ValuationSubring.subtype (LocalIntegers v))
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map (ValuationSubring.subtype (LocalIntegers v))))

include W in
omit [W.IsElliptic] in
theorem kramer_odd_duplication_data (h₂ : (2:k) ≠ 0) (x y : L)
    (h : (E).toAffine.Nonsingular x y) (hp : ¬(x ∈ A ∧ y ∈ A)) :
    ∃ z t : L, z ∉ A ∧ t ≠ 0 ∧ t^2 = shortRhs (E) z ∧
      (shortTangentNumerator (E) z/(2*t))^2-2*z=x := by
  let : (E).IsShortNF := ⟨by simp,by simp,by simp⟩
  let w := (A).valuation
  obtain ⟨hx,hy,_⟩ := reduction_pole_orders A W x y h.1 hp
  have hx₀ := (w).ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  have hy₀ := (w).ne_zero_iff.mp (zero_lt_one.trans (hx.trans hy)).ne'
  have hr : w x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  let r : A := ⟨x⁻¹,((A).valuation_le_one_iff _).mp hr.le⟩
  have hres : φ r = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr ((A).valuation_lt_one_iff r |>.mpr hr)
  let d := W.a₄*r^2
  let e := W.a₆*r^3
  have hd : φ d = 0 := by simp [d,hres]
  have he : φ e = 0 := by simp [e,hres]
  obtain ⟨z,hz,hf⟩ := good_duplication_lift v d e hd he h₂
  obtain ⟨t,ht⟩ := kramer_odd_duplication_square v d e z hd he hz h₂
  have hz₁ : w z = 1 := by
    apply ((A).valuation_eq_one_iff z).mp
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←IsLocalRing.residue_eq_zero_iff,hz,show (4:k)=2^2 by ring]
    exact pow_ne_zero _ h₂
  have ht₀ : t ≠ 0 := by
    intro ht₁
    rw [ht₁,zero_pow (by decide),zero_mul] at ht
    have h₀ := congrArg φ (show z^3+d*z+e=0 from Subtype.ext ht.symm)
    simp [hd,he,hz] at h₀
    exact (show (4:k) ≠ 0 by rw [show (4:k)=2^2 by ring]; exact pow_ne_zero _ h₂) h₀
  refine ⟨(z:L)*x,t*y,?_,mul_ne_zero ht₀ hy₀,?_,?_⟩
  · rw [←(A).valuation_le_one_iff,map_mul,hz₁,one_mul]
    exact hx.not_ge
  · have hy' := shortPoint_equation (E) x y h
    change y^2=x^3+(W.a₄:L)*x+W.a₆ at hy'
    change t^2*(1+((W.a₄:L)*x⁻¹^2)+(W.a₆:L)*x⁻¹^3) = (z:L)^3+(W.a₄:L)*x⁻¹^2*z+(W.a₆:L)*x⁻¹^3 at ht
    change (t*y)^2 = ((z:L)*x)^3 + (W.a₄:L)*((z:L)*x) + W.a₆
    rw [mul_pow,hy']
    field_simp at ht
    linear_combination ht
  · have hq := congrArg (A).subtype hf
    simp only [map_pow,map_mul,map_sub,map_add,map_ofNat] at hq
    change ((z:L)^2-(W.a₄:L)*x⁻¹^2)^2-8*((W.a₆:L)*x⁻¹^3)*z=
      4*((z:L)^3+(W.a₄:L)*x⁻¹^2*z+(W.a₆:L)*x⁻¹^3) at hq
    have hy' := shortPoint_equation (E) x y h
    change y^2=x^3+(W.a₄:L)*x+W.a₆ at hy'
    change t^2*(1+((W.a₄:L)*x⁻¹^2)+(W.a₆:L)*x⁻¹^3) =
      (z:L)^3+(W.a₄:L)*x⁻¹^2*z+(W.a₆:L)*x⁻¹^3 at ht
    change ((3*((z:L)*x)^2+(W.a₄:L))/(2*(t*y)))^2-2*((z:L)*x)=x
    field_simp at hq ht ⊢
    linear_combination hq - 4*(2*(z:L)+1)*x*ht - 4*(2*(z:L)+1)*x*t^2*hy'

include W in
theorem kramer_odd_halving (h₂ : (2:k) ≠ 0) (Q : P) (hq : pointReduction A W Q = 0) :
    ∃ R : P, pointReduction A W R = 0 ∧ 2 • R = Q := by
  cases Q with
  | zero => exact ⟨0,rfl,by simp [←Affine.Point.zero_def]⟩
  | some x y h =>
    have hp := (reduction_kernel_iff A W x y h).mp hq
    obtain ⟨z,t,hz,ht,he,hx⟩ := kramer_odd_duplication_data v W h₂ x y h hp
    let : (E).IsShortNF := ⟨by simp,by simp,by simp⟩
    have hh : (E).toAffine.Nonsingular z t := Affine.equation_iff_nonsingular.mp (by
      rw [Affine.equation_iff]
      simpa [shortRhs] using he)
    let U : P := .some z t hh
    have hr : pointReduction A W U = 0 :=
      pointReduction_some_nonintegral A W hh (fun e => hz e.1)
    have hX : (2 • U).xRep = (Affine.Point.some x y h).xRep := by
      obtain ⟨_,hU⟩ := shortPoint_double_formula (E) z t hh ht
      rw [show U = Affine.Point.some z t hh from rfl,hU,Affine.Point.xRep_some,
        Affine.Point.xRep_some,hx]
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hX with e|e
    · exact ⟨U,hr,e⟩
    · exact ⟨-U,by rw [reduction_neg,hr,neg_zero],by rw [smul_neg,e,neg_neg]⟩

end SelmerRank.HigherRecord

