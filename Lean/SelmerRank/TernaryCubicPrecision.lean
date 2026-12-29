import SelmerRank.TernaryCubicLocalCoset

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MvPolynomial Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {F : Type} [Field F]

def TernaryCubic.scale (c : F) (f : TernaryCubic F) : TernaryCubic F :=
  ⟨MvPolynomial.C c*f.val,f.property.C_mul c⟩

def TernaryCubic.difference (f h : TernaryCubic F) : TernaryCubic F :=
  ⟨f.val-h.val,f.property.sub h.property⟩

theorem TernaryCubic.scale_coordinates (c : F) (f : TernaryCubic F) (i : Fin 10) :
    (f.scale c).coordinates i=c*f.coordinates i :=
  MvPolynomial.coeff_C_mul _ _ _

theorem TernaryCubic.difference_coordinates (f h : TernaryCubic F) (i : Fin 10) :
    (f.difference h).coordinates i=f.coordinates i-h.coordinates i :=
  by simp [TernaryCubic.difference,TernaryCubic.coordinates]

theorem TernaryCubic.scale_transform (c : F) (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F) :
    (f.scale c).transform g=(f.transform g).scale c := by
  apply Subtype.ext
  simp only [TernaryCubic.scale,TernaryCubic.transform,map_mul,matrixSubstitution,bind₁_C_right]
  ring

theorem TernaryCubic.difference_transform (f h : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F) :
    (f.difference h).transform g=(f.transform g).difference (h.transform g) := by
  apply Subtype.ext
  simp [TernaryCubic.difference,TernaryCubic.transform,map_sub,mul_sub]

theorem TernaryCubic.scale_scale (c t : F) (f : TernaryCubic F) :
    (f.scale c).scale t=f.scale (t*c) := by
  apply Subtype.ext
  simp [TernaryCubic.scale,map_mul,mul_assoc]

theorem TernaryCubic.scale_one (f : TernaryCubic F) : f.scale 1=f := by
  apply Subtype.ext
  simp [TernaryCubic.scale]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def TernaryCubic.LocalCongruent (f h : TernaryCubic (LocalField v)) (j : ℕ) : Prop :=
  ∀ i,localValuation v (f.coordinates i-h.coordinates i)≤residueThreshold j

theorem TernaryCubic.localCongruent_symm {f h : TernaryCubic (LocalField v)} {j : ℕ}
    (he : f.LocalCongruent v h j) : h.LocalCongruent v f j := by
  intro i
  rw [← neg_sub,(localValuation v).map_neg]
  exact he i

theorem TernaryCubic.scale_difference_integral {f h : TernaryCubic (LocalField v)} {j : ℕ}
    (he : f.LocalCongruent v h j) :
    ((f.difference h).scale (localUniformizerPow v j)⁻¹).IsLocalIntegral v := by
  intro i
  rw [TernaryCubic.scale_coordinates,TernaryCubic.difference_coordinates,map_mul,map_inv₀,
    localUniformizerPow_value,inv_mul_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)]
  exact he i

theorem cubicCartan_scale_integral (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
    (k : Fin 3→ℕ) (j : ℕ) (hj : ∑ i,k i≤j) :
    ((f.transform (localCartanDiagonal v k)).scale (localUniformizerPow v j)).IsLocalIntegral v := by
  intro i
  rw [TernaryCubic.scale_coordinates,map_mul,localUniformizerPow_value]
  have h := cubicCartan_coordinate_valuation v f k i
  have h' : residueThreshold j*(localValuation v) ((f.transform (localCartanDiagonal v k)).coordinates i)≤
      residueThreshold (∑ l,k l)*(localValuation v) ((f.transform (localCartanDiagonal v k)).coordinates i) :=
    mul_le_mul' (residueThreshold_antitone hj) le_rfl
  refine h'.trans ?_
  rw [mul_comm (residueThreshold (∑ l,k l)),h]
  exact (mul_le_mul' (hf i) (residueThreshold_antitone (Nat.zero_le _))).trans_eq (by simp [residueThreshold])

theorem cubicLocalCongruent_discriminant (f h : TernaryCubic (LocalField v))
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (j : ℕ) (he : f.LocalCongruent v h j) :
    ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)-
      ternaryCubicDiscriminant (h.localIntegralCoeffs v hh)∈localResidueIdeal v j := by
  rw [← Ideal.Quotient.eq]
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  change φ (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))=
    φ (ternaryCubicDiscriminant (h.localIntegralCoeffs v hh))
  rw [ternaryCubicDiscriminant_map,ternaryCubicDiscriminant_map]
  congr 1
  funext i
  apply Ideal.Quotient.eq.mpr
  exact he i

theorem localNatOrder_eq_of_congruent {a b : LocalIntegers v} (ha : a≠0)
    (j : ℕ) (hj : localNatOrder v a<j) (h : a-b∈localResidueIdeal v j) :
    b≠0 ∧ localNatOrder v b=localNatOrder v a := by
  have hv : localValuation v (a-b:LocalIntegers v)≤residueThreshold j := h
  have hlt : localValuation v (a-b:LocalIntegers v)<localValuation v (a:LocalField v) := by
    refine hv.trans_lt ?_
    rw [localNatOrder_val v a ha,residueThreshold,residueThreshold,WithZero.exp_lt_exp]
    omega
  have hb : b≠0 := by
    intro hz
    rw [hz,sub_zero] at hlt
    exact (lt_irrefl _) hlt
  have he : localValuation v (b:LocalField v)=localValuation v (a:LocalField v) := by
    have he' : (b:LocalField v)=(a:LocalField v)-((a-b:LocalIntegers v):LocalField v) := by
      change _=(a:LocalField v)- (LocalIntegers v).subtype (a-b)
      rw [map_sub]
      exact (sub_sub_cancel (a:LocalField v) (b:LocalField v)).symm
    rw [he',(localValuation v).map_sub_eq_of_lt_left hlt]
  rw [localNatOrder_val v b hb,localNatOrder_val v a ha] at he
  exact ⟨hb,residueThreshold_injective he⟩

theorem cubicPrecision_one_way (hInv : FisherCubicDiscriminantInvariant v)
    (f h : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discriminant v≠0)
    (j : ℕ) (hj : 6*localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))≤j)
    (he : f.LocalCongruent v h j)
    (g : Matrix (Fin 3) (Fin 3) (LocalField v)) (hg : g.det≠0)
    (hfg : (f.transform g).IsLocalIntegral v) : (h.transform g).IsLocalIntegral v := by
  obtain ⟨z,hz,k,hm,h0,hk,U,V,hU,hV,hg'⟩ :=
    cubicCartan_actual_denominator_bound v hInv f hf hd g hg hfg
  have hbound : ∑ i,k i≤j := by
    have hh := hk 2
    rw [Fin.sum_univ_three,h0,zero_add]
    have hν := hk 1
    omega
  let t := localUniformizerPow v j
  let d := (f.difference h).scale t⁻¹
  have hdI : d.IsLocalIntegral v := f.scale_difference_integral v he
  have hDU : (d.transform U).IsLocalIntegral v := d.transform_localGL_integral v hdI U hU
  have hD := cubicCartan_scale_integral v (d.transform U) hDU k j hbound
  have hDV : ((d.transform (U*localCartanDiagonal v k*V)).scale t).IsLocalIntegral v := by
    simpa only [TernaryCubic.scale_transform,TernaryCubic.transform_mul] using
      TernaryCubic.transform_localGL_integral v _ hD V hV
  have hs : z • (U*localCartanDiagonal v k*V)=(z • (1:Matrix (Fin 3) (Fin 3) (LocalField v)))*
      (U*localCartanDiagonal v k*V) := by rw [Matrix.smul_mul,Matrix.one_mul]
  have hdg : ((d.transform g).scale t).IsLocalIntegral v := by
    rw [hg',hs,← TernaryCubic.transform_mul,TernaryCubic.transform_scalar _ z hz]
    exact hDV
  change ((((f.difference h).scale t⁻¹).transform g).scale t).IsLocalIntegral v at hdg
  rw [← TernaryCubic.scale_transform,TernaryCubic.scale_scale,
    mul_inv_cancel₀ (localUniformizerPow_nonzero v j),TernaryCubic.scale_one,
    TernaryCubic.difference_transform] at hdg
  intro i
  have hh := hdg i
  rw [TernaryCubic.difference_coordinates] at hh
  have hval := (localValuation v).map_sub ((f.transform g).coordinates i)
    ((f.transform g).coordinates i-(h.transform g).coordinates i)
  rw [sub_sub_cancel] at hval
  exact hval.trans (max_le (hfg i) hh)

/-- The complete set of admissible cubic Cartan cosets is determined
by the integral coefficients modulo p^(6(ν+1)). -/
theorem admissibleCubicCosets_eq_of_congruent (hInv : FisherCubicDiscriminantInvariant v)
    (f h : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v)
    (hd : f.discriminant v≠0) (j : ℕ)
    (hj : 6*(localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))+1)≤j)
    (he : f.LocalCongruent v h j) :
    admissibleCubicCosets v f=admissibleCubicCosets v h := by
  let a := ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)
  let b := ternaryCubicDiscriminant (h.localIntegralCoeffs v hh)
  change 6*(localNatOrder v a+1)≤j at hj
  have ha : a≠0 := by
    intro hz
    apply hd
    rw [← f.localIntegralDiscriminant_map v hf]
    change (a:LocalField v)=0
    rw [hz,ZeroMemClass.coe_zero]
  have hprec : localNatOrder v a<j := by omega
  have hc : a-b∈localResidueIdeal v j := cubicLocalCongruent_discriminant v f h hf hh j he
  obtain ⟨hb,hν⟩ := localNatOrder_eq_of_congruent v ha j hprec hc
  have hdh : h.discriminant v≠0 := by
    rw [← h.localIntegralDiscriminant_map v hh]
    exact fun hz=>hb (Subtype.ext hz)
  have hj' : 6*localNatOrder v a≤j := by omega
  have hj'' : 6*localNatOrder v b≤j := by rw [hν]; exact hj'
  ext q
  constructor
  · rintro ⟨g,hg,hfg,rfl⟩
    exact ⟨g,hg,cubicPrecision_one_way v hInv f h hf hd j hj' he g hg hfg,rfl⟩
  · rintro ⟨g,hg,hfg,rfl⟩
    exact ⟨g,hg,cubicPrecision_one_way v hInv h f hh hdh j hj''
      (TernaryCubic.localCongruent_symm v he) g hg hfg,rfl⟩

end SelmerRank
