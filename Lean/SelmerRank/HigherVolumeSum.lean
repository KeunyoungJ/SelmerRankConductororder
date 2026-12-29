import SelmerRank.HigherArchApprox
import SelmerRank.HigherWindowVolume

/-! Restoring the full Haar mass of a finite family of truncated
fundamental domains after summing their compact main terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4400
set_option Elab.async false
noncomputable section
open MeasureTheory Set NumberField
open scoped Classical ENNReal NumberField
namespace SelmerRank.HigherSiegel
open QuarticPoint (WeilPGL2Input)
open CubicWeilUnfold (localFactor scalar)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K]

theorem volume_sum {Q X : Type} [Fintype Q] [MeasurableSpace X]
    (μ : Measure X) (F S : Q → Set X) (hF : ∀ q, μ (F q) ≠ ⊤) (hS : ∀ q, MeasurableSet (S q))
    (C : Q → ℝ) (M w Z ε e d : ℝ) (hC : ∀ q, 0 ≤ C q) (hZ : 0 < Z)
    (hvol : ∀ q, μ (F q \ S q) ≤ ENNReal.ofReal (C q * Z^(-ε/e)))
    (hw : |w| ≤ M * Z^(d/e)) :
    |(∑ q, μ (F q)).toReal*w - (∑ q, (μ (F q ∩ S q)).toReal)*w| ≤
      M*(∑ q, C q)*Z^((d-ε)/e) := by
  rw [ENNReal.toReal_sum (fun q _ => hF q),Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q _ => restore_volume μ _ _ (hF q) (hS q) _ _ _ _ _ _ _
      (hC q) hZ (hvol q) hw)

theorem volume_finite {Q : Type} [Fintype Q] (A : Q → ℝ≥0∞) (c b : ℝ≥0∞)
    (hc : c ≠ 0) (hb : b ≠ ⊤) (h : c * ∑ q, A q = b) (q : Q) : A q ≠ ⊤ := by
  intro he
  have ht : ∑ i, A i = ⊤ := top_unique (he ▸ Finset.single_le_sum (f:=A)
    (fun _ _ => zero_le) (Finset.mem_univ q))
  rw [ht,ENNReal.mul_top hc] at h
  exact hb h.symm

section Four
open QuadricWeilBeta

theorem volumesFour (hW : WeilPGL2Input K) [Fintype (Class K)]
    (F : Class K → Set (QuadricWeilBeta.Arch K))
    (hF : ∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K)) :
    localFactor K 4 / scalar K ^ 18 * (∑ q, gauge K (F q)) = 4 := by
  let := gauge_haar hW
  have h (q : Class K) : MeasureTheory.covolume (gamma (beta q))
      (QuadricWeilBeta.Arch K) (gauge K) = gauge K (F q) := by
    let := gamma_discrete (beta q)
    let : Countable (gamma (beta q)) := countable_univ_iff.mp isLindelof_univ.countable_of_discrete
    exact (hF q).covolume_eq_volume _
  simpa only [h] using beta_mass hW

theorem restoreFour (hW : WeilPGL2Input K) [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFour q)
    (F : Class K → Set (QuadricWeilBeta.Arch K))
    (hF : ∀ q, IsFundamentalDomain (gammaFour q) (F q) (gauge K))
    (hcov : ∀ q, F q ⊆ cover (D q).B
      (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M w Z ε : ℝ, 0 < Z → |w| ≤ M * Z^((20:ℝ)/24) →
      let S := fun q => core (D q).B
        (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i))
        (spacing K 4) (ε*(Real.log Z/24))
      |(∑ q, gauge K (F q)).toReal*w - (∑ q, (gauge K (F q ∩ S q)).toReal)*w| ≤
        M*C*Z^(((20:ℝ)-ε)/24) := by
  have h (q : Class K) := complement_measure_four hW (D q).B (D q).hu
    (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i))
  choose C hC hv using h
  have hf := volume_finite (fun q => gauge K (F q)) _ _ factor_nonzero
    (by simp : (4:ℝ≥0∞) ≠ ⊤) (volumesFour hW F hF)
  refine ⟨∑ q, C q,Finset.sum_nonneg (fun q _ => hC q),fun M w Z ε hZ hw => ?_⟩
  exact volume_sum (gauge K) F _ hf (fun q => (compact_core (D q).B _
    (spacing_pos 4 (by decide)) _).isClosed.measurableSet) C M w Z ε 24 20
    hC hZ (fun q => hv q _ (hcov q) Z ε hZ) hw

end Four

section Five
open PfaffianWeilBeta

theorem volumesFive (hW : WeilPGL2Input K) [Fintype (Class K)]
    (F : Class K → Set (PfaffianWeilBeta.Arch K))
    (hF : ∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) :
    localFactor K 5 / scalar K ^ 48 * (∑ q, gauge K (F q)) = 5 := by
  let := gauge_haar hW
  have h (q : Class K) : MeasureTheory.covolume (gamma (beta q))
      (PfaffianWeilBeta.Arch K) (gauge K) = gauge K (F q) := by
    let := gamma_discrete (beta q)
    let : Countable (gamma (beta q)) := countable_univ_iff.mp isLindelof_univ.countable_of_discrete
    exact (hF q).covolume_eq_volume _
  simpa only [h] using beta_mass hW

theorem restoreFive (hW : WeilPGL2Input K) [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFive q)
    (F : Class K → Set (PfaffianWeilBeta.Arch K))
    (hF : ∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K))
    (hcov : ∀ q, F q ⊆ cover (D q).B
      (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M w Z ε : ℝ, 0 < Z → |w| ≤ M * Z^((50:ℝ)/60) →
      let S := fun q => core (D q).B
        (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i))
        (spacing K 5) (ε*(Real.log Z/60))
      |(∑ q, gauge K (F q)).toReal*w - (∑ q, (gauge K (F q ∩ S q)).toReal)*w| ≤
        M*C*Z^(((50:ℝ)-ε)/60) := by
  have h (q : Class K) := complement_measure_five hW (D q).B (D q).hu
    (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i))
  choose C hC hv using h
  have hf := volume_finite (fun q => gauge K (F q)) _ _ factor_nonzero
    (by simp : (5:ℝ≥0∞) ≠ ⊤) (volumesFive hW F hF)
  refine ⟨∑ q, C q,Finset.sum_nonneg (fun q _ => hC q),fun M w Z ε hZ hw => ?_⟩
  exact volume_sum (gauge K) F _ hf (fun q => (compact_core (D q).B _
    (spacing_pos 5 (by decide)) _).isClosed.measurableSet) C M w Z ε 60 50
    hC hZ (fun q => hv q _ (hcov q) Z ε hZ) hw

end Five

end SelmerRank.HigherSiegel
