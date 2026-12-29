import SelmerRank.CubicWeilSlices
import SelmerRank.CubicWeilLattice

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

theorem countable_GL (K : Type) [Field K] [NumberField K] (m : ℕ) :
    Countable (GL (Fin m) K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable (Matrix (Fin m) (Fin m) K) := by
    change Countable (Fin m → Fin m → K)
    infer_instance
  exact Units.val_injective.countable

section Local

variable (v : InfinitePlace K)

def rightAt (g : GL (Fin m) v.Completion) (G : Rows m v.Completion) : Rows m v.Completion :=
  fun i j => (Matrix.of G * g.val) i j

omit [NumberField K] in
private theorem rightAt_measurable (g : GL (Fin m) v.Completion) :
    Measurable (rightAt v g) := by
  unfold rightAt
  simp only [Matrix.mul_apply,Matrix.of_apply]
  fun_prop

omit [NumberField K] in
private theorem rightAt_rows (g : GL (Fin m) v.Completion) :
    Measure.map (rightAt v g) (rowsMeasure m (mixedPlaceVolume v)) =
      ENNReal.ofReal (‖g.val.det‖⁻¹ ^ (m*v.mult)) • rowsMeasure m (mixedPlaceVolume v) := by
  let c := ENNReal.ofReal (‖g.val.det‖⁻¹ ^ v.mult)
  let μ := fun _ : Fin m => vecMeasure m (mixedPlaceVolume v)
  have h : Measure.map g.valᵀ.mulVec (vecMeasure m (mixedPlaceVolume v)) =
      c • vecMeasure m (mixedPlaceVolume v) := by
    rw [CubicWeilLattice.place_matrix v _ (by rw [Matrix.det_transpose]; exact g.det_ne_zero),
      Matrix.det_transpose]
  have hm : Measurable g.valᵀ.mulVec := by
    change Measurable (fun (x : Fin m → v.Completion) i => ∑ j, g.valᵀ i j * x j)
    fun_prop
  have hh := pi_map_scaled μ μ (fun _ => g.valᵀ.mulVec) (fun _ => hm) (fun _ => c)
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => h)
  have he : rightAt v g = (fun x i => g.valᵀ.mulVec (x i)) := by
    funext x i j
    rw [Matrix.mulVec_transpose]
    rfl
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  rw [he,hh,Nat.mul_comm,pow_mul,ENNReal.ofReal_pow (by positivity)]

omit [NumberField K] in
theorem rightAt_preserving (g : GL (Fin m) v.Completion) :
    MeasurePreserving (rightAt v g) (gauge m v.mult (mixedPlaceVolume v))
      (gauge m v.mult (mixedPlaceVolume v)) := by
  let c := ENNReal.ofReal (‖g.val.det‖⁻¹ ^ (m*v.mult))
  have hp : MeasurePreserving (rightAt v g) (rowsMeasure m (mixedPlaceVolume v))
      (c • rowsMeasure m (mixedPlaceVolume v)) :=
    ⟨rightAt_measurable v g,rightAt_rows v g⟩
  have h₀ : c ≠ 0 := by
    have h := g.det_ne_zero
    unfold c
    positivity
  have hm := density_measurable (F:=v.Completion) m v.mult
  refine ⟨hp.measurable,?_⟩
  ext S hS
  apply (ENNReal.mul_right_inj h₀ (show c ≠ ⊤ from ENNReal.ofReal_ne_top)).mp
  rw [CubicWeilArch.gauge,Measure.map_apply hp.measurable hS,withDensity_apply _ (hp.measurable hS),
    withDensity_apply _ hS,← lintegral_const_mul _ hm]
  change _ = c • ∫⁻ x in S, density m v.mult x ∂rowsMeasure m (mixedPlaceVolume v)
  rw [← lintegral_smul_measure,← Measure.restrict_smul,← hp.setLIntegral_comp_preimage hS hm]
  apply lintegral_congr
  intro G
  have he : Matrix.of (rightAt v g G) = Matrix.of G * g.val := rfl
  rw [density,density,he,Matrix.det_mul,norm_mul,mul_inv,mul_pow,
    ENNReal.ofReal_mul (by positivity),mul_comm]
end Local

theorem right_preserving (g : GL (Fin m) K) :
    MeasurePreserving (right g) (archGauge K m) (archGauge K m) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge m v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  exact measurePreserving_pi _ _ (f:=fun v => rightAt v
    (GeneralLinearGroup.map (algebraMap K v.Completion) g)) (fun v => rightAt_preserving v _)

def Generic (k : Fin m) (G : Arch m K) :=
  CubicWeilUnfold.Regular G ∧ ∀ g : GL (Fin m) K, ∀ v, right g G v k k ≠ 0

theorem generic_ae (k : Fin m) :
    ∀ᵐ G ∂archGauge K m, Generic k G := by
  let : Countable (GL (Fin m) K) := countable_GL K m
  refine Eventually.and ((arch_regular m k).mono fun _ h => fun v => (h v).1)
    (ae_all_iff.mpr fun g => ?_)
  filter_upwards [(right_preserving g).quasiMeasurePreserving.ae (arch_regular m k)] with G hG
  exact fun v => (hG v).2

omit [NumberField K] in
theorem Generic.right {k : Fin m} {G : Arch m K} (hG : Generic k G) (g : GL (Fin m) K) :
    Generic k (CubicWeilUnfold.right g G) := by
  refine ⟨regular_right g hG.1,fun h v => ?_⟩
  rw [right_mul]
  exact hG.2 _ v

end SelmerRank.CubicWeilUnfold
