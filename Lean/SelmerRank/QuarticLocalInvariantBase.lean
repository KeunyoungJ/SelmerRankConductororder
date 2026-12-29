import SelmerRank.QuarticLocalChartMeasureFormula
import SelmerRank.QuarticWeightMeasurability
import SelmerRank.QuarticMattuckMass

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField MeasureTheory WeierstrassCurve Set Filter SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localValuation_originBall_isClopen (n : ℕ) :
    IsClopen {x : LocalField v | localValuation v x≤residueThreshold n} := by
  let z := localUniformizerPow v n
  have hz : localValuation v z=residueThreshold n := localUniformizerPow_value v n
  have hzn : z≠0 := localUniformizerPow_nonzero v n
  let val := localValuation v
  have hr : val.restrict z≠0 := (val.restrict.ne_zero_iff).mpr hzn
  have he : {x : LocalField v | localValuation v x≤residueThreshold n}=
      {x : LocalField v | val.restrict x≤val.restrict z} := by
    ext x
    change localValuation v x≤residueThreshold n ↔ val.restrict x≤val.restrict z
    rw [Valuation.restrict_le_iff]
    exact by rw [hz]
  rw [he]
  exact Valued.isClopen_closedBall (LocalField v) hr

def quarticLocalPairDiscriminant (p : Fin 2→LocalField v) : LocalField v :=
  4*(p 0)^3+27*(p 1)^2

def quarticLocalPairDepth (c : ℕ) : Set (Fin 2→LocalField v) :=
  {p | localValuation v (p 0)≤residueThreshold (4*c) ∧
       localValuation v (p 1)≤residueThreshold (6*c)}

def quarticLocalInvariantBase (c : ℕ) : Set (Fin 2→LocalField v) :=
  (quarticLocalPairDepth v c \ quarticLocalPairDepth v (c+1)) ∩
    {p | quarticLocalPairDiscriminant v p≠0}

theorem quarticLocalPairDepth_isClopen (c : ℕ) : IsClopen (quarticLocalPairDepth v c) :=
  ((localValuation_originBall_isClopen v (4*c)).preimage (continuous_apply 0)).inter
    ((localValuation_originBall_isClopen v (6*c)).preimage (continuous_apply 1))

theorem quarticLocalInvariantBase_isOpen (c : ℕ) :
    IsOpen (quarticLocalInvariantBase v c) := by
  apply IsOpen.inter ((quarticLocalPairDepth_isClopen v c).diff (quarticLocalPairDepth_isClopen v (c+1))).isOpen
  apply isOpen_ne_fun _ continuous_const
  unfold quarticLocalPairDiscriminant
  fun_prop

theorem quarticNormalizedPair_discriminant (f : BinaryQuartic (LocalField v)) :
    f.discInvariant=-110592*quarticLocalPairDiscriminant v (quarticNormalizedInvariantPair f) := by
  simp [quarticLocalPairDiscriminant,quarticNormalizedInvariantPair,BinaryQuartic.discInvariant,
    BinaryQuartic.normalizedA,BinaryQuartic.normalizedB]
  ring

theorem quarticNormalizedPair_mem_base (c : ℕ) (f : BinaryQuartic (LocalField v)) :
    quarticNormalizedInvariantPair f∈quarticLocalInvariantBase v c ↔
      f.nonsingular ∧ localValuation v f.normalizedA≤1 ∧ localValuation v f.normalizedB≤1 ∧
        quarticPlaceContent v f=c := by
  have hn : quarticLocalPairDiscriminant v (quarticNormalizedInvariantPair f)≠0↔f.nonsingular := by
    change _↔f.discInvariant≠0
    rw [quarticNormalizedPair_discriminant,mul_ne_zero_iff]
    norm_num
  change (_ ∧ quarticLocalPairDiscriminant v (quarticNormalizedInvariantPair f)≠0)↔_
  rw [hn,and_comm]
  apply and_congr_right
  intro h
  rw [quarticPlaceContent_thresholds v (c:ℤ) (by positivity) f h]
  simp only [Set.mem_sdiff,quarticLocalPairDepth,Set.mem_ofPred_eq,residueThreshold,
    quarticNormalizedInvariantPair,Matrix.cons_val_zero,Matrix.cons_val_one,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  tauto

def quarticLocalShortCurve (p : Fin 2→LocalField v) : WeierstrassCurve (LocalField v) :=
  ⟨0,0,0,p 0,p 1⟩

instance quarticLocalShortCurve_isShort (p : Fin 2→LocalField v) :
    (quarticLocalShortCurve v p).IsShortNF := ⟨rfl,rfl,rfl⟩

theorem quarticLocalShortCurve_elliptic (p : Fin 2→LocalField v)
    (hp : quarticLocalPairDiscriminant v p≠0) : (quarticLocalShortCurve v p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero,Δ_of_isShortNF]
  change -16*quarticLocalPairDiscriminant v p≠0
  exact mul_ne_zero (by norm_num) hp

theorem quarticLocalVector_deltaStar_ne_zero (x : Fin 5→LocalIntegers v) :
    quarticDeltaStarData.eval x≠0↔(quarticLocalVectorModel v x).nonsingular := by
  constructor
  · exact quarticLocalVectorModel_disc_ne_zero v x
  · intro h
    let hi := quarticLocalVectorModel_integral v x
    rw [quarticLocalVectorModel_deltaStar v x hi]
    apply mul_ne_zero (localNatCast_ne_zero v (by decide : (314928:ℕ)≠0))
    intro he
    apply h
    change (quarticLocalVectorModel v x).discInvariant=0
    rw [←BinaryQuartic.integralLift_discInvariant v _ hi,he,ZeroMemClass.coe_zero]

theorem quarticLocalWeight_zero_regular_open (a : IntegralContent K) :
    IsOpen {x : Fin 5→LocalIntegers v | quarticDeltaStarData.eval x≠0 ∧ quarticVectorPlaceWeight v a x=0} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨h₀,h₁⟩
  have hS : IsOpen {x : Fin 5→LocalIntegers v | quarticDeltaStarData.eval x≠0} :=
    isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval _)
  filter_upwards [hS.mem_nhds h₀,quarticVectorPlaceWeight_eventually_constant v a x h₀] with y hy he
  exact ⟨hy,he.trans h₁⟩

end SelmerRank
