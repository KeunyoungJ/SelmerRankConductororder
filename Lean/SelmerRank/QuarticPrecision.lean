import SelmerRank.QuarticBadRecord
import SelmerRank.TernaryCubicPrecision

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField

namespace SelmerRank
variable {F : Type} [Field F]

def BinaryQuartic.difference (f h : BinaryQuartic F) : BinaryQuartic F :=
  BinaryQuartic.ofCoeffs (fun i=>f.coeffs i-h.coeffs i)

theorem BinaryQuartic.difference_coeffs (f h : BinaryQuartic F) (i : Fin 5) :
    (f.difference h).coeffs i=f.coeffs i-h.coeffs i :=
  congrFun (BinaryQuartic.coeffs_ofCoeffs _) i

theorem BinaryQuartic.scaleCoeffs_coeffs (f : BinaryQuartic F) (t : F) (i : Fin 5) :
    (f.scaleCoeffs t).coeffs i=t*f.coeffs i := by fin_cases i <;> rfl

theorem BinaryQuartic.difference_transform (f h : BinaryQuartic F) (g : Matrix (Fin 2) (Fin 2) F) :
    (f.difference h).transform g=(f.transform g).difference (h.transform g) := by
  apply BinaryQuartic.eq_of_coeff_eq <;>
    simp [BinaryQuartic.difference,BinaryQuartic.transform,BinaryQuartic.substitute,
      BinaryQuartic.scaleCoeffs,BinaryQuartic.ofCoeffs,BinaryQuartic.coeffs] <;> ring

theorem BinaryQuartic.scaleCoeffs_transform (f : BinaryQuartic F) (t : F) (g : Matrix (Fin 2) (Fin 2) F) :
    (f.scaleCoeffs t).transform g=(f.transform g).scaleCoeffs t := by
  apply BinaryQuartic.eq_of_coeff_eq <;>
    simp [BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs] <;> ring

theorem BinaryQuartic.scaleCoeffs_mul (f : BinaryQuartic F) (t u : F) :
    (f.scaleCoeffs t).scaleCoeffs u=f.scaleCoeffs (u*t) := by
  apply BinaryQuartic.eq_of_coeff_eq <;> simp [BinaryQuartic.scaleCoeffs,mul_assoc]

theorem BinaryQuartic.scaleCoeffs_one (f : BinaryQuartic F) :
    f.scaleCoeffs 1=f := by
  apply BinaryQuartic.eq_of_coeff_eq <;> simp [BinaryQuartic.scaleCoeffs]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticIntegral_iff_coeffs (f : BinaryQuartic (LocalField v)) :
    f.IsLocalIntegral v ↔ ∀ i,localValuation v (f.coeffs i)≤1 := by
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4⟩

def BinaryQuartic.LocalCongruent (f h : BinaryQuartic (LocalField v)) (j : ℕ) : Prop :=
  ∀ i,localValuation v (f.coeffs i-h.coeffs i)≤residueThreshold j

theorem BinaryQuartic.localCongruent_symm {f h : BinaryQuartic (LocalField v)} {j : ℕ}
    (he : f.LocalCongruent v h j) : h.LocalCongruent v f j := by
  intro i
  rw [← neg_sub,(localValuation v).map_neg]
  exact he i

theorem quartic_scale_difference_integral {f h : BinaryQuartic (LocalField v)} {j : ℕ}
    (he : f.LocalCongruent v h j) :
    ((f.difference h).scaleCoeffs (localUniformizerPow v j)⁻¹).IsLocalIntegral v := by
  apply (quarticIntegral_iff_coeffs v _).mpr
  intro i
  rw [BinaryQuartic.scaleCoeffs_coeffs,BinaryQuartic.difference_coeffs,map_mul,map_inv₀,
    localUniformizerPow_value,inv_mul_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)]
  exact he i

theorem quartic_scale_integral (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (j : ℕ) : (f.scaleCoeffs (localUniformizerPow v j)).IsLocalIntegral v := by
  apply (quarticIntegral_iff_coeffs v _).mpr
  intro i
  rw [BinaryQuartic.scaleCoeffs_coeffs,map_mul,localUniformizerPow_value]
  exact (mul_le_mul' (residueThreshold_antitone (Nat.zero_le j))
    ((quarticIntegral_iff_coeffs v f).mp hf i)).trans_eq (by simp [residueThreshold])

theorem quarticCartan_scale_integral (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (k j : ℕ) (hj : 2*k≤j) :
    ((f.transform !![localUniformizerPow v k,0;0,1]).scaleCoeffs (localUniformizerPow v j)).IsLocalIntegral v := by
  rw [BinaryQuartic.transform_diagonal f _ (localUniformizerPow_nonzero v k)]
  have ht := localUniformizerPow_value v k
  have hs := localUniformizerPow_value v j
  have h0 : residueThreshold j≤1 := by simp [residueThreshold]
  have hk : residueThreshold k≤1 := by simp [residueThreshold]
  have hk' : residueThreshold k^2≤1 := pow_le_one₀ zero_le hk
  refine ⟨?_,?_,?_,?_,?_⟩
  · change localValuation v (localUniformizerPow v j * ((localUniformizerPow v k)^2 * f.a₀)) ≤ 1
    rw [map_mul,map_mul,map_pow,ht,hs]
    exact (mul_le_mul' h0 (mul_le_mul' hk' hf.1)).trans_eq (by simp)
  · change localValuation v (localUniformizerPow v j * (localUniformizerPow v k * f.a₁)) ≤ 1
    rw [map_mul,map_mul,ht,hs]
    exact (mul_le_mul' h0 (mul_le_mul' hk hf.2.1)).trans_eq (by simp)
  · change localValuation v (localUniformizerPow v j * f.a₂) ≤ 1
    rw [map_mul,hs]
    exact (mul_le_mul' h0 hf.2.2.1).trans_eq (by simp)
  · change localValuation v (localUniformizerPow v j * (f.a₃/localUniformizerPow v k)) ≤ 1
    rw [map_mul,map_div₀,ht,hs,← mul_div_assoc,div_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)]
    exact (mul_le_mul' (residueThreshold_antitone (show k≤j by omega)) hf.2.2.2.1).trans_eq (by simp)
  · change localValuation v (localUniformizerPow v j * (f.a₄/(localUniformizerPow v k)^2)) ≤ 1
    rw [map_mul,map_div₀,map_pow,ht,hs,residueThreshold_pow,← mul_div_assoc,
      div_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)]
    exact (mul_le_mul' (residueThreshold_antitone hj) hf.2.2.2.2).trans_eq (by simp)

theorem quarticCongruent_discriminant (f h : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (j : ℕ)
    (he : f.LocalCongruent v h j) :
    (f.integralLift v hf).discInvariant-(h.integralLift v hh).discInvariant ∈localResidueIdeal v j := by
  rw [← Ideal.Quotient.eq]
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  change φ (f.integralLift v hf).discInvariant=φ (h.integralLift v hh).discInvariant
  rw [← BinaryQuartic.map_discInvariant,← BinaryQuartic.map_discInvariant]
  congr 1
  apply BinaryQuartic.eq_of_coeff_eq
  · exact Ideal.Quotient.eq.mpr (he 0)
  · exact Ideal.Quotient.eq.mpr (he 1)
  · exact Ideal.Quotient.eq.mpr (he 2)
  · exact Ideal.Quotient.eq.mpr (he 3)
  · exact Ideal.Quotient.eq.mpr (he 4)

theorem quarticPrecision_one_way (f h : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant≠0) (j : ℕ)
    (hj : 2*localNatOrder v (f.integralLift v hf).discInvariant+1≤j)
    (he : f.LocalCongruent v h j) (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : g.det≠0)
    (hfg : (f.transform g).IsLocalIntegral v) :
    (h.transform g).IsLocalIntegral v ∧ (f.transform g).LocalCongruent v (h.transform g) 1 := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  obtain ⟨z,k,hz,hk,u,w,hu,hw,hgw⟩ := quartic_cartan_denominator_bound v f hf hd g hg hfg
  let t := localUniformizerPow v j
  let d := (f.difference h).scaleCoeffs t⁻¹
  have hdi : d.IsLocalIntegral v := quartic_scale_difference_integral v he
  have hdu := d.transform_localGL2_integral v hdi u hu
  have hdd := quarticCartan_scale_integral v (d.transform u) hdu k (j-1) (by omega)
  have hdw := BinaryQuartic.transform_localGL2_integral v _ hdd w hw
  have hds : ((d.transform g).scaleCoeffs (localUniformizerPow v (j-1))).IsLocalIntegral v := by
    rw [hgw,show z • (u * !![localUniformizerPow v k,0;0,1] * w) =
      (z • 1)*(u * !![localUniformizerPow v k,0;0,1] * w) by rw [Matrix.smul_mul,Matrix.one_mul],
      ← BinaryQuartic.transform_mul,BinaryQuartic.transform_scalar _ z hz]
    simpa only [BinaryQuartic.scaleCoeffs_transform,BinaryQuartic.transform_mul] using hdw
  have htransform : ((d.transform g).scaleCoeffs (localUniformizerPow v (j-1))).scaleCoeffs
      (localUniformizerPow v 1) = (f.transform g).difference (h.transform g) := by
    rw [BinaryQuartic.scaleCoeffs_mul,← localUniformizerPow_add,show 1+(j-1)=j by omega]
    change (((f.difference h).scaleCoeffs t⁻¹).transform g).scaleCoeffs t = _
    rw [← BinaryQuartic.scaleCoeffs_transform,BinaryQuartic.scaleCoeffs_mul,
      mul_inv_cancel₀ (localUniformizerPow_nonzero v j),BinaryQuartic.scaleCoeffs_one,
      BinaryQuartic.difference_transform]
  have hcong : (f.transform g).LocalCongruent v (h.transform g) 1 := by
    intro i
    have hval := (quarticIntegral_iff_coeffs v _).mp hds i
    have hh := congrArg (fun p=>p.coeffs i) htransform
    rw [BinaryQuartic.scaleCoeffs_coeffs,BinaryQuartic.difference_coeffs] at hh
    rw [← hh,map_mul,localUniformizerPow_value]
    exact (mul_le_mul' le_rfl hval).trans_eq (mul_one _)
  refine ⟨(quarticIntegral_iff_coeffs v _).mpr (fun i=>?_ ),hcong⟩
  have hv := (localValuation v).map_sub ((f.transform g).coeffs i)
    ((f.transform g).coeffs i-(h.transform g).coeffs i)
  rw [sub_sub_cancel] at hv
  exact hv.trans (max_le ((quarticIntegral_iff_coeffs v _).mp hfg i)
    ((hcong i).trans (by simp [residueThreshold])))

theorem quarticResidue_eq_of_congruent {f h : BinaryQuartic (LocalField v)}
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (he : f.LocalCongruent v h 1) :
    localQuarticResidue v f hf=localQuarticResidue v h hh := by
  have hres (i : Fin 5) : IsLocalRing.residue (LocalIntegers v) ((f.integralLift v hf).coeffs i) =
      IsLocalRing.residue (LocalIntegers v) ((h.integralLift v hh).coeffs i) := by
    apply sub_eq_zero.mp
    rw [← map_sub,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
    have hcoeff (p : BinaryQuartic (LocalField v)) (hp : p.IsLocalIntegral v) :
        ((p.integralLift v hp).coeffs i:LocalField v)=p.coeffs i := by fin_cases i <;> rfl
    change localValuation v (((f.integralLift v hf).coeffs i:LocalField v) -
      ((h.integralLift v hh).coeffs i:LocalField v)) ≤ residueThreshold 1
    rw [hcoeff,hcoeff]
    exact he i
  exact BinaryQuartic.eq_of_coeff_eq (hres 0) (hres 1) (hres 2) (hres 3) (hres 4)

theorem admissibleQuarticCosets_eq_of_congruent
    (f h : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v)
    (hd : f.discInvariant≠0) (j : ℕ)
    (hj : 2*localNatOrder v (f.integralLift v hf).discInvariant+1≤j)
    (he : f.LocalCongruent v h j) :
    h.discInvariant≠0 ∧
      localNatOrder v (h.integralLift v hh).discInvariant=localNatOrder v (f.integralLift v hf).discInvariant ∧
      admissibleQuarticCosets v f=admissibleQuarticCosets v h ∧
      smoothAdmissibleQuarticCosets v f=smoothAdmissibleQuarticCosets v h := by
  have hdf : (f.integralLift v hf).discInvariant≠0 := by
    intro hz
    exact hd (by rw [← BinaryQuartic.integralLift_discInvariant v f hf,hz,ZeroMemClass.coe_zero])
  obtain ⟨hdi,hν⟩ := localNatOrder_eq_of_congruent v hdf j (by omega)
    (quarticCongruent_discriminant v f h hf hh j he)
  have hdh : h.discInvariant≠0 := by
    rw [← BinaryQuartic.integralLift_discInvariant v h hh]
    exact fun hz=>hdi (Subtype.ext hz)
  have hj' : 2*localNatOrder v (h.integralLift v hh).discInvariant+1≤j := by rwa [hν]
  have h₁ := quarticPrecision_one_way v f h hf hd j hj he
  have h₂ := quarticPrecision_one_way v h f hh hdh j hj' (BinaryQuartic.localCongruent_symm v he)
  refine ⟨hdh,hν,?_ ,?_⟩
  · ext q
    constructor
    · rintro ⟨g,hg,hfg,hq⟩
      exact ⟨g,hg,(h₁ g hg hfg).1,hq⟩
    · rintro ⟨g,hg,hfg,hq⟩
      exact ⟨g,hg,(h₂ g hg hfg).1,hq⟩
  · ext q
    constructor
    · rintro ⟨g,hg,hfg,hs,hq⟩
      obtain ⟨hi,hc⟩ := h₁ g hg hfg
      refine ⟨g,hg,hi,?_ ,hq⟩
      unfold localQuarticSmooth at hs ⊢
      rwa [←quarticResidue_eq_of_congruent v hfg hi hc]
    · rintro ⟨g,hg,hfg,hs,hq⟩
      obtain ⟨hi,hc⟩ := h₂ g hg hfg
      refine ⟨g,hg,hi,?_ ,hq⟩
      unfold localQuarticSmooth at hs ⊢
      rwa [←quarticResidue_eq_of_congruent v hfg hi hc]

end SelmerRank
