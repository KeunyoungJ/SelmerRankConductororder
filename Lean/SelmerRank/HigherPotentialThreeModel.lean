import SelmerRank.HigherPotentialMinimal
import SelmerRank.HigherGoodHensel
import SelmerRank.HigherSwanGroup

/-! A normal form at negative j-order using only a power of two in the
denominators. At residue characteristic three it becomes integral when
the splitting parameter is integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
variable (W : WeierstrassCurve (LocalField v))

theorem potential_three_model (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) :
    ∃ (d t : F) (C : VariableChange F), d = -W.c₆/W.c₄ ∧ d ≠ 0 ∧ w t < 1 ∧ C.u = 1 ∧
      C • W = ⟨0,d/4,0,-36*d^2*t,-d^3*t⟩ := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨h₄,h₆,hv,hj⟩ := local_potential_invariants v W hW h
  let d := -W.c₆/W.c₄
  let t := W.Δ / W.c₆^2
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₆) h₄
  have ht : w t < 1 := by
    rw [show t = W.Δ / W.c₆^2 from rfl,map_div₀,map_pow,hv,div_lt_iff₀ (show 0 < w W.c₄^3 from pow_pos ((w).pos_iff.mpr h₄) _),one_mul]
    exact hj
  have e₄ : W.c₄ = d^2*(1+1728*t) := by
    unfold d t
    field_simp
    linear_combination -W.c_relation
  have e₆ : W.c₆ = -d^3*(1+1728*t) := by
    rw [show -d^3 = -d*d^2 by ring,mul_assoc,←e₄]
    unfold d
    field_simp
  let D : VariableChange F := ⟨1,d/12,0,0⟩
  let S := W.toShortNF • W
  refine ⟨d,t,D * W.toShortNF,rfl,hd,ht,by simp [D,toShortNF,toCharNeTwoNF,VariableChange.mul_def],?_⟩
  obtain ⟨ha,hb⟩ := local_scaled_short_coefficients v W 1
  have hS : localScaledShort v W 1 = S := by
    rw [localScaledShort,show (⟨1,0,0,0⟩ : VariableChange F) = 1 from rfl,one_smul]
  rw [hS] at ha hb
  let : S.IsShortNF := inferInstanceAs (W.toShortNF • W).IsShortNF
  rw [mul_smul]
  change D • S = _
  ext <;> simp only [D,variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,ha,hb,e₄,e₆,inv_one,Units.val_one,a₁_of_isShortNF,a₂_of_isShortNF,a₃_of_isShortNF] <;> ring


theorem potential_three_four (hv : residueCharacteristic v = 3) : w (4:F) = 1 := by
  have h : IsUnit (4:A) := by simpa using local_prime_unit v 4 (by rw [hv]; decide)
  have he := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp h
  change w ((LocalIntegers v).subtype (4:A)) = 1 at he
  rw [map_ofNat] at he
  exact he

open MvPolynomial in
theorem potential_three_root (hv : residueCharacteristic v = 3) (t : F) (ht : w t < 1) :
    ∃ z : F, z^3+z^2/4-36*t*z-t = 0 := by
  let f := (LocalIntegers v).subtype
  obtain ⟨b,hb⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one (r:=t) ht.le
  obtain ⟨a,ha⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one (r:=(4:F)⁻¹)
    (by change w ((4:F)⁻¹) ≤ 1; rw [map_inv₀,potential_three_four v hv,inv_one])
  change f b = t at hb
  change f a = (4:F)⁻¹ at ha
  have h₄ : (4:F) ≠ 0 := (w).ne_zero_iff.mp (by rw [potential_three_four v hv]; exact one_ne_zero)
  have h₁ : (4:A)*a = 1 := by
    apply Subtype.ext
    change f (4*a) = f 1
    rw [map_mul,map_one,map_ofNat,ha,mul_inv_cancel₀ h₄]
  have h₂ : (3:k) = 0 := (CharP.cast_eq_zero_iff k (residueCharacteristic v) 3).mpr (by rw [hv])
  have h₃ : φ a = 1 := by
    have e := congrArg φ h₁
    rw [map_mul,map_ofNat,map_one,show (4:k) = 1 by linear_combination h₂,one_mul] at e
    exact e
  have h₀ : φ b = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff (v:=w)).mpr (by change w (f b) < 1; rw [hb]; exact ht))
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ =>
    X 0 ^ 3 + C a * X 0 ^ 2 - C (36*b) * X 0 - C b
  have he (i : Fin 1) : 0 - eval (fun _ => -1) (p i) ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [p,h₃,h₀]; ring
  obtain ⟨z,_,hz⟩ := regularPolynomial_local_lift v p (fun _ => -1) (fun _ => 0) he (by
    rw [Matrix.det_fin_one]
    simp [p,h₃,h₀,h₂]
    exact (show (2:k) ≠ 0 from fun h => one_ne_zero (by linear_combination h₂-h)))
  refine ⟨f (z 0),?_⟩
  have h := congrArg f (hz 0)
  simp only [p,eval_C,eval_X,map_sub,map_add,map_mul,map_pow,
    map_zero,map_ofNat,ha,hb] at h
  rw [div_eq_mul_inv,mul_comm (f (z 0)^2)]
  exact h


theorem potential_three_torsion (hv : residueCharacteristic v = 3)
    (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) :
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ 2 • P = 0 := by
  obtain ⟨d,t,C,_,_,ht,hu,hC⟩ := potential_three_model v W hW h
  obtain ⟨z,hz⟩ := potential_three_root v hv t ht
  let x := d*z
  have he : (C • W).toAffine.Equation x 0 := by
    rw [hC,Affine.equation_iff]
    change (0:F)^2 + 0*x*0 + 0*0 = x^3 + d/4*x^2 + -36*d^2*t*x + -d^3*t
    unfold x
    linear_combination -d^3 * hz
  have h₁ : W.a₁ + 2*C.s = 0 := by
    have h' := congrArg WeierstrassCurve.a₁ hC
    rw [variableChange_a₁,hu,inv_one,Units.val_one,one_mul] at h'
    exact h'
  have h₃ : W.a₃+C.r*W.a₁+2*C.t = 0 := by
    have h' := congrArg WeierstrassCurve.a₃ hC
    rw [variableChange_a₃,hu,inv_one,Units.val_one,one_pow,one_mul] at h'
    exact h'
  let y := C.s*x + C.t
  have hq : W.toAffine.Equation (x+C.r) y := by
    rw [Affine.equation_iff'] at he ⊢
    simp only [toAffine,variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
      variableChange_a₆,hu,inv_one,Units.val_one,one_pow,one_mul] at he
    unfold y
    linear_combination he
  have hp := (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hW).mp hq
  refine ⟨.some _ _ hp,Affine.Point.some_ne_zero hp,?_⟩
  rw [two_nsmul]
  apply Affine.Point.add_self_of_Y_eq
  unfold y
  rw [Affine.negY]
  linear_combination x*h₁+h₃


theorem potential_three_minimal (hv : residueCharacteristic v = 3)
    (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) (hmin : W.IsMinimal A)
    (n : ℤ) (hn : w (-W.c₆/W.c₄) = WithZero.exp (-n)) : n = 0 ∨ n = 1 := by
  let := hmin
  obtain ⟨m,h₄,_,hr,_⟩ := local_potential_orders v W hW h
  rw [hn,WithZero.exp_injective.eq_iff] at hr
  have hi : w W.c₄ ≤ 1 := by
    rw [←integralModel_c₄_eq A W]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  rw [h₄,←WithZero.exp_zero,WithZero.exp_le_exp] at hi
  by_contra hn'
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨d,t,C,hD,_,ht,hu,hC⟩ := potential_three_model v W hW h
  let u := Units.map (algebraMap K F).toMonoidHom (globalUniformizer v)
  have hU : w (u⁻¹:Fˣ).val = WithZero.exp 1 := by
    rw [Units.val_inv_eq_inv_val,map_inv₀,show w u.val = WithZero.exp (-1) from by
      simpa [u] using localValuation_uniformizer v 1,←WithZero.exp_neg]
    norm_num
  have hd : w ((u⁻¹:Fˣ).val^2*d) ≤ 1 := by
    rw [map_mul,map_pow,hU,hD,hn,←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_zero,
      WithZero.exp_le_exp,nsmul_eq_mul]
    omega
  have hc : w (-36:F) ≤ 1 := by
    rw [(w).map_neg]
    exact (adicCompletionIntegers.integers K v).map_le_one (36:A)
  let D : VariableChange F := ⟨u,0,0,0⟩
  have hI : ((D*C) • W).IsIntegral A := by
    rw [mul_smul,hC]
    apply local_integral_of_coefficients v
    refine ⟨by simp [D,variableChange_a₁],?_,by simp [D,variableChange_a₃],?_,?_⟩
    · simp only [D,variableChange_a₂,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
      rw [←mul_div_assoc,map_div₀,potential_three_four v hv,div_one]
      exact hd
    · simp only [D,variableChange_a₄,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
      rw [show (u⁻¹:Fˣ).val^4 * (-36*d^2*t) = -36*((u⁻¹:Fˣ).val^2*d)^2*t by ring,
        map_mul,map_mul,map_pow]
      simpa only [one_mul,one_pow] using mul_le_mul' (mul_le_mul' hc (pow_le_pow_left₀ zero_le hd 2)) ht.le
    · simp only [D,variableChange_a₆,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0)]
      rw [show (u⁻¹:Fˣ).val^6 * (-d^3*t) = -((u⁻¹:Fˣ).val^2*d)^3*t by ring,
        map_mul,(w).map_neg,map_pow]
      simpa only [one_mul,one_pow] using mul_le_mul' (pow_le_pow_left₀ zero_le hd 3) ht.le
  have h' := local_minimal_valuation v W hW hmin (D*C) hI
  have hU' : (D*C).u = u := by simp [D,hu,VariableChange.mul_def]
  rw [variableChange_Δ,map_mul,map_pow,hU',hU,mul_le_iff_le_one_left ((w).pos_iff.mpr hW),
    ←WithZero.exp_nsmul,←WithZero.exp_zero,WithZero.exp_le_exp] at h'
  norm_num at h'

end SelmerRank.HigherRecord
