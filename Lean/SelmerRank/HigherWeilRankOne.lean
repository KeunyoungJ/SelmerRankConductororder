import SelmerRank.HigherWeilWindows

/-! The rank-one archimedean representative system uses the ideal classes and the unit fundamental domain. -/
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

omit [NumberField K] in
theorem rank_one_scalar (g : GL (Fin 1) K) :
    g = GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i
  fin_cases j
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
  exact (Matrix.det_fin_one _).symm

omit [NumberField K] in
theorem rank_one_regular (G : Arch 1 K) : Regular G ↔ CubicWeilUnit.Regular (pivot 0 G) := by
  unfold Regular CubicWeilUnit.Regular
  simp only [Matrix.det_fin_one,pivot,Matrix.of_apply]

def rankOneTuple (c : Cl K) : Ideals 1 K := dilate 1 c

theorem rank_one_cover (I : Ideals 1 K) (G : Arch 1 K) (hG : Regular G) :
    ∃ c : Cl K, ∃ g : GL (Fin 1) K, Arrow I (rankOneTuple c) g ∧
      pivot 0 (right g G) ∈ CubicWeilUnit.domain K := by
  obtain ⟨a,ha⟩ := scale_rep (I 0)
  let c := ClassGroup.mk K (I 0)
  let g := GeneralLinearGroup.scalar (Fin 1) a
  have hg : Arrow I (rankOneTuple c) g := by
    apply (arrow_scalar_iff _ _ _).mpr
    intro i
    fin_cases i
    simpa [rankOneTuple,dilate,c] using ha
  obtain ⟨u,hu,_⟩ := CubicWeilUnit.domain_exact ((rank_one_regular _).mp (regular_right g hG))
  refine ⟨c,g * GeneralLinearGroup.scalar (Fin 1) (integralUnits K u),hg.mul (scalar_unit _ u),?_⟩
  rw [←right_mul,pivot_scalar]
  exact hu


theorem rank_one_unique (I : Ideals 1 K) (G : Arch 1 K)
    {c d : Cl K} {g h : GL (Fin 1) K} (hg : Arrow I (rankOneTuple c) g)
    (hh : Arrow I (rankOneTuple d) h)
    (hx : pivot 0 (right g G) ∈ CubicWeilUnit.domain K)
    (hy : pivot 0 (right h G) ∈ CubicWeilUnit.domain K) : c = d ∧ g = h := by
  have hs := hg.inv.mul hh
  rw [rank_one_scalar (g⁻¹*h)] at hs
  obtain ⟨he,u,hu⟩ := (scalar_dilate_iff 1 c d _).mp hs
  have hv : g * GeneralLinearGroup.scalar (Fin 1) (integralUnits K u) = h := by
    rw [hu,←rank_one_scalar,mul_inv_cancel_left]
  rw [←hv,←right_mul,pivot_scalar] at hy
  have hu' : u = 1 := (CubicWeilUnit.domain_exact hx.1).unique hy
    (by rw [CubicWeilUnit.unit_one,one_mul]; exact hx)
  rw [hu',map_one,map_one,mul_one] at hv
  exact ⟨he,hv⟩

def rankOneSystem (K : Type) [Field K] [NumberField K] : System K 1 (Cl K) where
  tuple := rankOneTuple
  domain _ := pivot 0 ⁻¹' CubicWeilUnit.domain K
  measurable _ := CubicWeilUnit.domain_measurable.preimage
    (Measurable.of_eval fun v => (measurable_pi_apply (0 : Fin 1)).comp
      ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply v)))
  regular _ _ h := (rank_one_regular _).mpr h.1
  exact_ae I := Eventually.of_forall fun G hG => by
    obtain ⟨c,g,hg,hx⟩ := rank_one_cover I G hG
    refine ⟨(c,g),⟨hg,hx⟩,?_⟩
    rintro ⟨d,h⟩ ⟨hh,hy⟩
    obtain ⟨he,hv⟩ := rank_one_unique I G hh hg hy hx
    exact Prod.ext he hv


theorem rank_one_local_gauge {F : Type} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (μ : Measure F) [SigmaFinite μ] (d : ℕ) :
    MeasurePreserving (fun G : Rows 1 F => G 0 0) (CubicWeilArch.gauge 1 d μ) (central μ d) := by
  have h : MeasurePreserving (fun G : Rows 1 F => G 0 0) (rowsMeasure 1 μ) μ :=
    (measurePreserving_funUnique μ (Fin 1)).comp (measurePreserving_funUnique (vecMeasure 1 μ) (Fin 1))
  refine ⟨h.measurable,?_⟩
  ext S hS
  rw [CubicWeilArch.gauge,central,Measure.map_apply h.measurable hS,withDensity_apply _ (h.measurable hS),
    withDensity_apply _ hS,← h.setLIntegral_comp_preimage hS (scaleFactor_measurable d)]
  apply lintegral_congr
  intro G
  simp only [density,scaleFactor,Matrix.det_fin_one,Matrix.of_apply,one_mul]

theorem rank_one_gauge : MeasurePreserving (pivot (0 : Fin 1)) (archGauge K 1) (archCentral K) := by
  let (v : InfinitePlace K) : SigmaFinite (central (mixedPlaceVolume v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  unfold archGauge archCentral
  apply measurePreserving_pi _ _ (f:=fun (v : InfinitePlace K) (G : Rows 1 v.Completion) => G 0 0)
  intro v
  exact rank_one_local_gauge (mixedPlaceVolume v) v.mult


theorem rank_one_window (I : Ideals 1 K) :
    (pivot (0 : Fin 1)) ⁻¹' CubicWeilUnit.domain K ∩ window I 1 =
      (pivot (0 : Fin 1)) ⁻¹' CubicWeilUnit.logSlice K 1 (Real.log (∏ i, norm (I i))) := by
  ext G
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,window,CubicWeilUnit.logSlice,one_mul,Nat.cast_one]
  refine and_congr_right fun hG => ?_
  have h := (rank_one_regular G).mpr hG.1
  have hi : (∏ i, norm (I i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (norm_pos _).ne'
  rw [Real.log_mul hi
      (CubicWeilUnfold.modulus_pos h).ne']
  unfold modulus
  rw [Real.log_prod (fun v _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (h v)))]
  simp only [Real.log_pow,Matrix.det_fin_one,Matrix.of_apply,CubicWeilUnit.logNorm,CubicWeilUnit.localLog,pivot]

theorem rank_one_mass (K : Type) [Field K] [NumberField K] : mass K 1 1 = classMass K := by
  have he : mass K 1 1 = (rankOneSystem K).total 1 :=
    System.compare (canonical K 1) (rankOneSystem K) 1
  rw [he,System.total]
  have h (c : Cl K) : archGauge K 1 ((rankOneSystem K).domain c ∩ window ((rankOneSystem K).tuple c) 1) =
      CubicWeilUnit.mass K := by
    change archGauge K 1 (pivot 0 ⁻¹' CubicWeilUnit.domain K ∩ window _ 1) = _
    rw [rank_one_window,rank_one_gauge.measure_preimage (CubicWeilUnit.logSlice_measurable _ _).nullMeasurableSet,
      CubicWeilUnit.logSlice_mass 1 (by decide),Nat.cast_one,div_one]
  simp_rw [h]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,classMass,Nat.card_eq_fintype_card]

end SelmerRank.HigherRecord
