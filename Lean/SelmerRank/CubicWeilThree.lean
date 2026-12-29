import SelmerRank.CubicWeilMarkedIntegral
import SelmerRank.CubicWeilSource
import SelmerRank.CubicWeilIntegral

/-! Evaluation of the actual PGL₃ covolume using the PGL₂ input.
The archimedean and finite normalizations are kept separate until the
last cancellation, including the complex-place powers of two. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold
variable {K : Type} [Field K] [NumberField K]

def localFactor (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  ENNReal.ofReal (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) m)

def scalar (K : Type) [Field K] [NumberField K] := ENNReal.ofReal (covol K)

def discScale (K : Type) [Field K] [NumberField K] := correction K * scalar K

theorem localFactor_nonzero (m : ℕ) : localFactor K m ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (representationGoodFactor_product m).2).ne'

theorem localFactor_finite (m : ℕ) : localFactor K m ≠ ⊤ := ENNReal.ofReal_ne_top

theorem scalar_nonzero : scalar K ≠ 0 := (ENNReal.ofReal_pos.mpr integerLattice_covolume_pos).ne'

theorem scalar_finite : scalar K ≠ ⊤ := ENNReal.ofReal_ne_top

theorem correction_nonzero : correction K ≠ 0 := by unfold correction; positivity

theorem correction_finite : correction K ≠ ⊤ := by unfold correction; finiteness

theorem discScale_nonzero : discScale K ≠ 0 := mul_ne_zero correction_nonzero scalar_nonzero

theorem discScale_finite : discScale K ≠ ⊤ := ENNReal.mul_ne_top correction_finite scalar_finite

theorem discScale_eq :
    discScale K = ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|) := by
  rw [discScale,scalar,covol,mixedEmbedding.covolume_integerLattice,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat,
    ← ENNReal.inv_pow,← mul_assoc]
  change correction K * (correction K)⁻¹ * _ = _
  rw [ENNReal.mul_inv_cancel correction_nonzero correction_finite,one_mul]

theorem local_scale (m n : ℕ) :
    ENNReal.ofReal ((∏' v : FinitePrime K, representationGoodFactor (primeNorm v) m) /
      (Real.sqrt |(discr K : ℝ)|)^n) = localFactor K m / discScale K ^ n := by
  have hp : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos_of_pos (abs_pos.mpr (by
    exact_mod_cast discr_ne_zero K))
  rw [ENNReal.ofReal_div_of_pos (pow_pos hp _),ENNReal.ofReal_pow hp.le,discScale_eq]
  rfl

theorem quartic_factor :
    (∏' v : FinitePrime K, quarticWeilLocalMass v) =
      ∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 2 := by
  apply tprod_congr
  intro v
  rw [quarticWeilLocalMass_eq]
  simp [representationGoodFactor,specialLinearFactor,one_div]

theorem quartic_mass (hW : WeilPGL2Input K) (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i))
    (hE : exact₂ H) :
    localFactor K 2 / discScale K ^ 3 * secondMass H = 2 := by
  have h := hW (quarticWeilDomain H) (quarticWeilDomain_measurable H hH) (quarticWeilDomain_exact H hE)
  rw [quarticWeilTamagawaMeasure,Measure.smul_apply,smul_eq_mul,quartic_factor,local_scale] at h
  have he := quarticWeilDomain_measure H hH
  rw [quarticWeilBaseMeasure_gauge,Measure.smul_apply,smul_eq_mul,he] at h
  unfold secondMass
  simp_rw [quarticWeilArchGauge_eq,Measure.smul_apply,smul_eq_mul,ENNReal.tsum_mul_left]
  exact h

theorem cubic_mass (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q)) (hE : exact₃ F) :
    cubicWeilCovolume K = localFactor K 3 / discScale K ^ 8 * thirdMass F := by
  have h := cubicWeilDomain_exact F hE
  rw [← h.mass (cubicWeilDomain_measurable F hF),cubicWeilTamagawaMeasure,Measure.smul_apply,
    smul_eq_mul,cubicWeilLocalMass_product,local_scale,cubicWeilDomain_measure F hF]
  rfl

theorem classMass_nonzero : classMass K ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (CubicWeilUnit.mass_pos).ne'

theorem classMass_finite : classMass K ≠ ⊤ :=
  ENNReal.mul_ne_top (by finiteness) CubicWeilUnit.mass_ne_top

theorem markedWeight_finite : markedWeight K ≠ ⊤ := by
  unfold markedWeight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun J => (pow_pos (norm_pos _) _).le) norm_cube_summable]
  exact ENNReal.ofReal_ne_top

theorem second_eq (hW : WeilPGL2Input K) (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i))
    (hE : exact₂ H) :
    localFactor K 2 * secondMass H = 2 * discScale K ^ 3 := by
  have h := quartic_mass hW H hH hE
  rw [← ENNReal.mul_div_right_comm] at h
  rw [mul_comm 2]
  exact ((ENNReal.eq_div_iff (pow_ne_zero _ discScale_nonzero)
    (ENNReal.pow_ne_top discScale_finite)).mp h.symm).symm

theorem second_finite (hW : WeilPGL2Input K) (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i))
    (hE : exact₂ H) : secondMass H ≠ ⊤ := by
  intro he
  have h := second_eq hW H hH hE
  rw [he,ENNReal.mul_top (localFactor_nonzero 2)] at h
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top discScale_finite) h.symm

theorem result_finite (hW : WeilPGL2Input K) (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i))
    (hE : exact₂ H) : resultMass H ≠ ⊤ := by
  have h := second_finite hW H hH hE
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top markedWeight_finite)
    (ENNReal.div_ne_top (ENNReal.mul_ne_top classMass_finite h)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ correction_nonzero)))

theorem third_eq (hW : WeilPGL2Input K) (F : Family₃ K) (H : Family₂ K)
    (hF : ∀ i, MeasurableSet (F i)) (hH : ∀ i, MeasurableSet (H i))
    (hE : exact₃ F) (hE' : exact₂ H) :
    correction K ^ 8 * resultMass H = classMass K * thirdMass F / 3 := by
  have he := source_mass F hF (resultMass H) (result_finite hW H hH hE') (fun B hB => by
    rw [unfold_marked F H hF hH hE hE' (test B) (test_measurable hB)
      (fun A D g z G h _ => test_invariant B A D g z G h)]
    exact dst_sum H hH hB)
  have h := sum_D₃_window F hF (by norm_num : (0:ℝ) < 1)
  rw [he] at h
  unfold correction
  rw [h]
  unfold classMass thirdMass
  simp only [div_eq_mul_inv]
  ac_rfl

theorem result_eq (hW : WeilPGL2Input K) (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i))
    (hE : exact₂ H) :
    localFactor K 3 * resultMass H = classMass K * scalar K ^ 8 := by
  have he : localFactor K 3 * markedWeight K = localFactor K 2 := finite_cancel_ennreal
  have hp : ENNReal.ofReal (covol K ^ 5) = scalar K ^ 5 :=
    ENNReal.ofReal_pow integerLattice_covolume_pos.le _
  have hc := pow_ne_zero 3 (correction_nonzero (K:=K))
  have hf := ENNReal.pow_ne_top (n:=3) (correction_finite (K:=K))
  unfold resultMass
  rw [hp, ← mul_assoc (localFactor K 3),mul_left_comm (localFactor K 3),he,mul_assoc,
    ← mul_div_assoc,mul_left_comm (localFactor K 2), second_eq hW H hH hE,
    discScale, mul_pow]
  rw [show classMass K * (2 * (correction K ^ 3 * scalar K ^ 3)) =
    classMass K * scalar K ^ 3 * (2 * correction K ^ 3) by ac_rfl,
    ENNReal.mul_div_cancel_right (mul_ne_zero (by norm_num) hc)
      (ENNReal.mul_ne_top (by norm_num) hf)]
  rw [mul_left_comm,← pow_add]

theorem value_from_domains (hW : WeilPGL2Input K) (F : Family₃ K) (H : Family₂ K)
    (hF : ∀ i, MeasurableSet (F i)) (hH : ∀ i, MeasurableSet (H i))
    (hE : exact₃ F) (hE' : exact₂ H) : cubicWeilCovolume K = 3 := by
  have he := third_eq hW F H hF hH hE hE'
  have h := (ENNReal.eq_div_iff (by norm_num : (3:ℝ≥0∞) ≠ 0) (by finiteness)).mp he
  rw [cubic_mass F hF hE,← ENNReal.mul_div_right_comm,eq_comm,ENNReal.eq_div_iff
    (pow_ne_zero 8 discScale_nonzero) (ENNReal.pow_ne_top discScale_finite),eq_comm]
  apply (ENNReal.mul_right_inj (classMass_nonzero (K:=K)) classMass_finite).mp
  rw [mul_left_comm (classMass K) (localFactor K 3),← h, mul_left_comm (localFactor K 3) 3,
    mul_left_comm (localFactor K 3) (correction K ^ 8),result_eq hW H hH hE',
    discScale,mul_pow]
  ac_rfl

theorem cubicWeilCovolume_three (hW : WeilPGL2Input K) : cubicWeilCovolume K = 3 := by
  have hf (q : CubicAdelicClass K) : ∃ D : Set (CubicArchGroup K), MeasurableSet D ∧
      ∀ x, ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta q), t.val*x ∈ D := by
    let Γ := cubicBetaArchGroup (cubicAdelicNormalizedBeta q)
    let : DiscreteTopology Γ := cubicBetaArchGroup_discrete _
    let : Countable Γ := cubicBetaArchGroup_countable _
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows Γ
    exact ⟨_,subgroupFundamentalSet_measurable Γ U hU,
      subgroupFundamentalSet_existsUnique Γ U hcov hsep⟩
  have hh (q : QuarticAdelicClass K) : ∃ D : Set (QuarticArchGroup K), MeasurableSet D ∧
      ∀ x, ∃! t : quarticBetaArchGroup q, t.val*x ∈ D := by
    let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
    let := quarticBetaArchGroup_countable q
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows (quarticBetaArchGroup q)
    exact ⟨_,subgroupFundamentalSet_measurable (quarticBetaArchGroup q) U hU,
      subgroupFundamentalSet_existsUnique (quarticBetaArchGroup q) U hcov hsep⟩
  choose F hmF huF using hf
  choose H hmH huH using hh
  exact value_from_domains hW F H hmF hmH huF huH

end SelmerRank.CubicWeilUnfold
