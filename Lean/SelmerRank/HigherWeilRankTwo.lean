import SelmerRank.HigherWeilRankOne
import SelmerRank.HigherWeilRecurrence
import SelmerRank.HigherWeilPair

/-! The marked-vector formula for GL₂ uses rank one as its starting value. The Euler product cancels the sum over first-coordinate ideals. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open CubicWeilFinite CubicWeilArch CubicWeilUnfold QuarticArchChart QuarticPoint CubicPoint
open HigherWeilClasses HigherWeilWindows CubicNormIndex
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

open HigherWeilMarked HigherWeilUnfold
open HigherWeilFinite (localProduct norm_power_euler norm_power_summable weight_finite product)

theorem rank_one_recurrence (K : Type) [Field K] [NumberField K] :
    mass K 2 1 = HigherWeilUnfold.resultMass K 1 := by
  have hf : HigherWeilUnfold.resultMass K 1 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weight_finite (by decide)))
    ((rank_one_mass K).trans_ne classMass_finite)
  apply HigherWeilUnfold.source_mass _ hf
  intro B hB
  rw [unfold_marked (test B) (test_measurable hB)
    (fun I J g z G h _ => test_invariant B I J g z G h)]
  exact HigherWeilUnfold.dst_sum hB

theorem rank_two_euler (K : Type) [Field K] [NumberField K] :
    localFactor K 2 * HigherWeilFinite.markedWeight K 2 = 1 := by
  have hp := product (K:=K) (n:=2) (by decide)
  have hf : (∑' J : IntegralContent K, norm (first J)^2) = (localProduct K 2)⁻¹ := by
    refine (norm_power_euler (n:=1) (by decide)).unique ((hp.1.inv₀ hp.2.ne').congr_fun ?_)
    intro v
    simp [specialLinearFactor,one_div]
  change ENNReal.ofReal (localProduct K 2) * (∑' J : IntegralContent K, ENNReal.ofReal (norm (first J)^2)) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun J => (pow_pos (norm_pos _) _).le)
    (norm_power_summable (n:=1) (by decide)),hf,ENNReal.ofReal_inv_of_pos hp.2]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp.2).ne' ENNReal.ofReal_ne_top

theorem rank_two_mass (K : Type) [Field K] [NumberField K] :
    localFactor K 2 * mass K 2 1 = classMass K * scalar K ^ 3 := by
  rw [rank_one_recurrence,HigherWeilUnfold.resultMass,rank_one_mass,
    ENNReal.ofReal_pow (show 0 ≤ covol K from integerLattice_covolume_pos.le)]
  change localFactor K 2 * (scalar K ^ 3 * HigherWeilFinite.markedWeight K 2 * classMass K) = _
  rw [←mul_assoc,←mul_assoc,mul_comm (localFactor K 2) (scalar K ^ 3),mul_assoc (scalar K ^ 3),
    rank_two_euler,mul_one,mul_comm]


theorem rank_two_window (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i)) (hE : exact₂ H) :
    correction K ^ 3 * mass K 2 1 = classMass K * secondMass H / 2 := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  have hm : mass K 2 1 = (quartic H hH hE).total 1 :=
    System.compare (canonical K 2) (quartic H hH hE) 1
  have h := sum_D₂_window H hH (by norm_num : (0:ℝ) < 1)
  change correction K ^ 3 * (quartic H hH hE).total 1 = _ at h
  rw [hm,h]
  unfold classMass secondMass
  simp only [div_eq_mul_inv]
  ac_rfl

theorem rank_two_quotient (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i)) (hE : exact₂ H) :
    localFactor K 2 / discScale K ^ 3 * secondMass H = 2 := by
  have hx : classMass K * secondMass H = 2 * (correction K ^ 3 * mass K 2 1) := by
    rw [rank_two_window H hH hE,ENNReal.mul_div_cancel (by norm_num) (by finiteness)]
  have hs : localFactor K 2 * secondMass H = 2 * discScale K ^ 3 := by
    apply (ENNReal.mul_right_inj (classMass_nonzero (K:=K)) classMass_finite).mp
    rw [mul_left_comm,hx,mul_left_comm (localFactor K 2) 2,
      mul_left_comm (localFactor K 2) (correction K ^ 3),rank_two_mass,discScale,mul_pow]
    ac_rfl
  rw [←ENNReal.mul_div_right_comm,hs,ENNReal.mul_div_cancel_right
    (pow_ne_zero 3 discScale_nonzero) (ENNReal.pow_ne_top discScale_finite)]


theorem quartic_domain_mass (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i)) (hE : exact₂ H) :
    quarticWeilTamagawaMeasure K (quarticWeilDomain H) = 2 := by
  rw [quarticWeilTamagawaMeasure,Measure.smul_apply,smul_eq_mul,quartic_factor,local_scale,
    quarticWeilBaseMeasure_gauge,Measure.smul_apply,smul_eq_mul,quarticWeilDomain_measure H hH]
  have h := rank_two_quotient H hH hE
  unfold secondMass at h
  simp_rw [quarticWeilArchGauge_eq,Measure.smul_apply,smul_eq_mul,ENNReal.tsum_mul_left] at h
  exact h

theorem quartic_tamagawa_invariant :
    (quarticWeilTamagawaMeasure K).IsMulLeftInvariant := by
  let : (quarticWeilArchMixed K).IsMulLeftInvariant := QuarticPGLChart.archChart_invariant mixedPlaceVolume
  let : (quarticWeilBaseMeasure K).IsMulLeftInvariant := by
    unfold quarticWeilBaseMeasure
    infer_instance
  rw [quarticWeilTamagawaMeasure,quarticWeilBaseMeasure_gauge]
  infer_instance

theorem quartic_diagonal_countable : Countable (quarticWeilDiagonal (K:=K)).range := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable (Matrix (Fin 2) (Fin 2) K) := by
    change Countable (Fin 2 → Fin 2 → K)
    infer_instance
  let : Countable (GL (Fin 2) K) := Units.val_injective.countable
  let : Countable (PGL(Fin 2,K)) := ProjGenLinGroup.mk_surjective.countable
  let : Countable ((PGL(Fin 2,K))ᵐᵒᵖ) := MulOpposite.unop_injective.countable
  exact (Set.countable_range (quarticWeilDiagonal (K:=K))).to_subtype

theorem quartic_fundamental {D : Set (QuarticWeilGroup K)} (hD : MeasurableSet D)
    (hd : quarticWeilRepresentativeSet D) :
    IsFundamentalDomain (quarticWeilDiagonal (K:=K)).range D (quarticWeilTamagawaMeasure K) := by
  let : Countable (quarticWeilDiagonal (K:=K)).range := quartic_diagonal_countable
  apply IsFundamentalDomain.mk' hD.nullMeasurableSet
  intro z
  obtain ⟨g,hg,hu⟩ := hd z
  refine ⟨⟨_,g,rfl⟩,hg,?_⟩
  rintro ⟨_,h,rfl⟩ hh
  exact Subtype.ext (congrArg quarticWeilDiagonal (hu h hh))

theorem weil_pgl2_direct (K : Type) [Field K] [NumberField K] : WeilPGL2Input K := by
  intro D hD hd
  have hh (q : QuarticAdelicClass K) : ∃ A : Set (QuarticArchGroup K), MeasurableSet A ∧
      ∀ x, ∃! t : quarticBetaArchGroup q, t.val*x ∈ A := by
    let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
    let := quarticBetaArchGroup_countable q
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows (quarticBetaArchGroup q)
    exact ⟨_,subgroupFundamentalSet_measurable (quarticBetaArchGroup q) U hU,
      subgroupFundamentalSet_existsUnique (quarticBetaArchGroup q) U hcov hsep⟩
  choose H hmH huH using hh
  let : Countable (quarticWeilDiagonal (K:=K)).range := quartic_diagonal_countable
  let : (quarticWeilTamagawaMeasure K).IsMulLeftInvariant := quartic_tamagawa_invariant
  exact ((quartic_fundamental hD hd).measure_eq (quartic_fundamental
    (quarticWeilDomain_measurable H hmH) (quarticWeilDomain_exact H huH))).trans
      (quartic_domain_mass H hmH huH)

end SelmerRank.HigherRecord
