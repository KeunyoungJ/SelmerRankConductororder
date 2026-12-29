import SelmerRank.QuarticLocalHaarPushforward

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open NumberField Matrix Set MeasureTheory
open scoped Classical NumberField ENNReal Topology NNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticPairDilation (t : LocalField v) :
    (Fin 2→LocalField v) →L[LocalField v] (Fin 2→LocalField v) :=
  (Matrix.diagonal ![t^4,t^6]).toLin'.toContinuousLinearMap

theorem quarticPairDilation_apply (t : LocalField v) (p : Fin 2→LocalField v) :
    quarticPairDilation v t p=![t^4*p 0,t^6*p 1] := by
  rw [quarticPairDilation,LinearMap.coe_toContinuousLinearMap',Matrix.toLin'_apply]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem quarticPairDilation_det (t : LocalField v) : (quarticPairDilation v t).det=t^10 := by
  rw [quarticPairDilation,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',
    Matrix.det_diagonal,Fin.prod_univ_two]
  change t^4*t^6=t^10
  ring

theorem quarticPairDilation_leftInverse (t : LocalField v) (ht : t≠0) :
    Function.LeftInverse (quarticPairDilation v t⁻¹) (quarticPairDilation v t) := by
  intro p
  rw [quarticPairDilation_apply,quarticPairDilation_apply]
  funext i
  fin_cases i <;> simp [inv_pow,ht]

theorem quarticPairDilation_discriminant (t : LocalField v) (p : Fin 2→LocalField v) :
    quarticLocalPairDiscriminant v (quarticPairDilation v t p)=
      t^12*quarticLocalPairDiscriminant v p := by
  simp [quarticLocalPairDiscriminant,quarticPairDilation_apply]
  ring

theorem quarticPairDilation_mem_depth (c r : ℕ) (p : Fin 2→LocalField v) :
    quarticPairDilation v (localUniformizerPow v c) p∈quarticLocalPairDepth v (c+r) ↔
      p∈quarticLocalPairDepth v r := by
  rw [quarticPairDilation_apply]
  unfold quarticLocalPairDepth
  simp only [Set.mem_ofPred_eq,Matrix.cons_val_zero,Matrix.cons_val_one,map_mul,map_pow,
    localUniformizerPow_value,residueThreshold_pow]
  have h4 : 0<residueThreshold (4*c) := zero_lt_iff.mpr WithZero.exp_ne_zero
  have h6 : 0<residueThreshold (6*c) := zero_lt_iff.mpr WithZero.exp_ne_zero
  rw [Nat.mul_add 4 c r,Nat.mul_add 6 c r,←residueThreshold_mul,←residueThreshold_mul,
    mul_le_mul_iff_right₀ h4,mul_le_mul_iff_right₀ h6]

theorem quarticPairDilation_mem_base (c : ℕ) (p : Fin 2→LocalField v) :
    quarticPairDilation v (localUniformizerPow v c) p∈quarticLocalInvariantBase v c ↔
      p∈quarticLocalInvariantBase v 0 := by
  have h0 : quarticPairDilation v (localUniformizerPow v c) p∈quarticLocalPairDepth v c ↔
      p∈quarticLocalPairDepth v 0 := by
    simpa only [Nat.add_zero] using quarticPairDilation_mem_depth v c 0 p
  have h₁ := quarticPairDilation_mem_depth v c 1 p
  have ht : localUniformizerPow v c ^ 12≠0 := pow_ne_zero _ (localUniformizerPow_nonzero v c)
  simp only [quarticLocalInvariantBase,Set.mem_inter_iff,Set.mem_sdiff,Set.mem_ofPred_eq,
    quarticPairDilation_discriminant,mul_ne_zero_iff,zero_add,h0,h₁]
  tauto

theorem quarticLocalPairDepth_zero_compact : IsCompact (quarticLocalPairDepth v 0) := by
  have he : quarticLocalPairDepth v 0=Set.univ.pi (fun _ : Fin 2=>(LocalIntegers v : Set (LocalField v))) := by
    ext p
    simp only [quarticLocalPairDepth,Set.mem_ofPred_eq,Set.mem_univ_pi,Fin.forall_fin_two]
    change _ ↔ (localValuation v) (p 0) ≤ 1 ∧ (localValuation v) (p 1) ≤ 1
    simp [residueThreshold]
  rw [he]
  exact isCompact_univ_pi (fun _=>localRing_isCompact v)

theorem localUniformizerPow_norm (c : ℕ) :
    ‖localUniformizerPow v c‖=(primeNorm v^c)⁻¹ := by
  rw [NumberField.FinitePlace.norm_def]
  change ((WithZeroMulInt.toNNReal _ (localValuation v (localUniformizerPow v c)):ℝ≥0):ℝ)=_
  rw [localUniformizerPow_value,residueThreshold,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,WithZero.log_exp,NNReal.coe_zpow,
    _root_.zpow_neg,zpow_natCast]
  rfl

theorem quarticPairDilation_image_mass (hI : IgusaLocalChangeOfVariablesInput K)
    (c : ℕ) {D : Set (Fin 2→LocalField v)} (hD : MeasurableSet D)
    (hsub : D⊆quarticLocalPairDepth v 0) :
    localFieldVectorHaar v 2 (quarticPairDilation v (localUniformizerPow v c) '' D)=
      ENNReal.ofReal ((primeNorm v^(10*c))⁻¹)*localFieldVectorHaar v 2 D := by
  let t := localUniformizerPow v c
  let L := quarticPairDilation v t
  have ht : t≠0 := localUniformizerPow_nonzero v c
  have hdet : ‖L.det‖=(primeNorm v^(10*c))⁻¹ := by
    rw [quarticPairDilation_det,norm_pow,localUniformizerPow_norm,inv_pow,←pow_mul,Nat.mul_comm]
  exact hI v (Fin 2) (Or.inl (by decide)) L (quarticLocalPairDepth v 0) _
    (quarticLocalPairDepth_isClopen v 0).isOpen (quarticLocalPairDepth_zero_compact v)
    (quarticPairDilation_leftInverse v _ ht).injective.injOn (inv_pos.mpr (pow_pos (primeNorm_pos v) _))
    (fun x _=>⟨L.analyticAt x,L,L.hasStrictFDerivAt,hdet⟩) D hsub hD

theorem quarticLocalInvariantBase_dilation (hI : IgusaLocalChangeOfVariablesInput K) (c : ℕ) :
    Measure.map (quarticPairDilation v (localUniformizerPow v c)⁻¹)
        ((localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v c))=
      ENNReal.ofReal ((primeNorm v^(10*c))⁻¹) •
        (localFieldVectorHaar v 2).restrict (quarticLocalInvariantBase v 0) := by
  let t := localUniformizerPow v c
  let L := quarticPairDilation v t
  let M := quarticPairDilation v t⁻¹
  have hML : Function.LeftInverse M L := quarticPairDilation_leftInverse v _ (localUniformizerPow_nonzero v c)
  have hLM : Function.LeftInverse L M := by
    simpa only [inv_inv] using quarticPairDilation_leftInverse v t⁻¹
      (inv_ne_zero (localUniformizerPow_nonzero v c))
  ext D hD
  rw [Measure.map_apply M.continuous.measurable hD,
    Measure.restrict_apply (hD.preimage M.continuous.measurable),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hD]
  have he : M ⁻¹' D ∩ quarticLocalInvariantBase v c=L '' (D∩quarticLocalInvariantBase v 0) := by
    ext x
    constructor
    · rintro ⟨hx,hB⟩
      exact ⟨M x,⟨hx,(quarticPairDilation_mem_base v c _).1 ((hLM x).symm ▸ hB)⟩,hLM x⟩
    · rintro ⟨y,⟨hy,hB⟩,rfl⟩
      refine ⟨?_,(quarticPairDilation_mem_base v c y).2 hB⟩
      change M (L y)∈D
      rwa [hML y]
  rw [he]
  exact quarticPairDilation_image_mass v hI c
    (hD.inter (quarticLocalInvariantBase_isOpen v 0).measurableSet) (fun _ hp=>hp.2.1.1)

end SelmerRank
