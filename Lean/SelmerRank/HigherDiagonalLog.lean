import SelmerRank.HigherDiagonalSupport

/-! The reduced full boundary on the graph and its log canonical bundle. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
variable {n : ℕ}

def fullIdeal (n : ℕ) : (scheme n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨fullSupport n,full_support_closed n⟩

theorem full_reduced (n : ℕ) : IsReduced (fullIdeal n).subscheme :=
  vanish_reduced (Y := scheme n) ⟨fullSupport n,full_support_closed n⟩

theorem full_range (n : ℕ) : Set.range (fullIdeal n).subschemeι = fullSupport n :=
  (fullIdeal n).range_subschemeι

private theorem full_reduced_ker {X Y : Scheme.{0}} [IsReduced X] (f : X ⟶ Y) :
    f.ker = Scheme.IdealSheafData.vanishingIdeal f.ker.support := by
  have h : Scheme.IdealSheafData.vanishingIdeal (X := X) ⊤ = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  have he : f.ker = Scheme.IdealSheafData.vanishingIdeal (.closure (f '' (⊤ : TopologicalSpace.Closeds X))) := by
    rw [← Scheme.IdealSheafData.map_bot,← h,Scheme.IdealSheafData.map_vanishingIdeal]
  rw [he]
  congr 1

theorem fullIdeal_chart (i : SchemeChartIndex n) :
    (fullIdeal n).comap (chartMap i) =
      Scheme.IdealSheafData.vanishingIdeal
        ⟨(chartMap i) ⁻¹' fullSupport n,(full_support_closed n).preimage (chartMap i).continuous⟩ := by
  let : IsOpenImmersion (chartMap i) := chartMap_open i
  let : IsReduced (fullIdeal n).subscheme := full_reduced n
  let f := pullback.fst (chartMap i) (fullIdeal n).subschemeι
  let g := pullback.snd (chartMap i) (fullIdeal n).subschemeι
  let : IsOpenImmersion g := MorphismProperty.of_isPullback (IsPullback.of_hasPullback
    (chartMap i) (fullIdeal n).subschemeι) (chartMap_open i)
  let : IsReduced (pullback (chartMap i) (fullIdeal n).subschemeι) := isReduced_of_isOpenImmersion g
  change f.ker = _
  rw [full_reduced_ker f]
  congr 1
  apply TopologicalSpace.Closeds.ext
  have : QuasiCompact f := inferInstance
  rw [Scheme.Hom.support_ker]
  change closure (Set.range ⇑(pullback.fst (chartMap i) (fullIdeal n).subschemeι)) = _
  rw [Scheme.Pullback.range_fst,full_range]
  exact ((full_support_closed n).preimage (chartMap i).continuous).closure_eq

def fullChartSection (i : SchemeChartIndex n) : Γ(principalPatch (chartDenominator i), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (ChartRing i))).inv.hom
    (algebraMap _ (ChartRing i) (fullBoundaryRows i).equation)

theorem fullIdeal_chartTop (i : SchemeChartIndex n) :
    let U := (⟨⊤,isAffineOpen_top (principalPatch (chartDenominator i))⟩ :
      (principalPatch (chartDenominator i)).affineOpens)
    ((fullIdeal n).comap (chartMap i)).ideal U = Ideal.span {fullChartSection i} := by
  intro U
  rw [fullIdeal_chart,Scheme.IdealSheafData.vanishingIdeal_ideal]
  let R := CommRingCat.of (ChartRing i)
  let e := Scheme.ΓSpecIso R
  let a : R := algebraMap _ (ChartRing i) (fullBoundaryRows i).equation
  have he := ((fullBoundaryRows i).local_equation _ (chartDenominator_ne i) ((chartMap i) ⁻¹' fullSupport n)
    (full_chart_equation i)).2
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (chartMap i) ⁻¹' fullSupport n) =
    Ideal.span {e.inv.hom a}
  have hU : U.2.fromSpec = Spec.map e.inv := by
    change (isAffineOpen_top (Spec R)).fromSpec = _
    rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv]
  rw [hU]
  ext b
  rw [PrimeSpectrum.mem_vanishingIdeal,Ideal.mem_span_singleton]
  constructor
  · intro hb
    have hv : e.hom.hom b ∈ PrimeSpectrum.vanishingIdeal ((chartMap i) ⁻¹' fullSupport n) := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro x hx
      have h' := hb (Spec.map e.hom x) (by
        change chartMap i (Spec.map e.inv (Spec.map e.hom x)) ∈ fullSupport n
        have heq : Spec.map e.hom ≫ Spec.map e.inv = 𝟙 (Spec R) := by
          rw [← Spec.map_comp,e.inv_hom_id,Spec.map_id]
        have hh : Spec.map e.inv (Spec.map e.hom x) = x :=
          congrArg (fun f : Spec R ⟶ Spec R => f x) heq
        exact hh.symm ▸ hx)
      exact h'
    have hdiv : a ∣ e.hom.hom b := Ideal.mem_span_singleton.mp (he ▸ hv)
    obtain ⟨c,hc⟩ := hdiv
    refine ⟨e.inv.hom c,?_⟩
    have hid : e.inv.hom (e.hom.hom b) = b :=
      congrArg (fun f : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) => f.hom b) e.hom_inv_id
    exact hid ▸ ((congrArg e.inv.hom hc).trans (map_mul _ _ _))
  · rintro ⟨c,rfl⟩ x hx
    have hc := (PrimeSpectrum.mem_vanishingIdeal _ _).mp
      (he.symm ▸ Ideal.mem_span_singleton_self a) (Spec.map e.inv x) hx
    exact x.asIdeal.mul_mem_right c hc

theorem fullChartSection_regular (i : SchemeChartIndex n) :
    fullChartSection i ∈ nonZeroDivisors Γ(principalPatch (chartDenominator i), ⊤) := by
  let R := CommRingCat.of (ChartRing i)
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have h := ((fullBoundaryRows i).local_equation _ (chartDenominator_ne i) ((chartMap i) ⁻¹' fullSupport n)
    (full_chart_equation i)).1
  have hm : (nonZeroDivisors (ChartRing i)).map e = nonZeroDivisors Γ(Spec R, ⊤) :=
    MulEquivClass.map_nonZeroDivisors e
  rw [← hm]
  exact ⟨_,h,rfl⟩


variable [NeZero n]

theorem full_atlas_equation (i : SchemeChartIndex n) :
    (atlas n).IsEquation (fullIdeal n) i
      (algebraMap (BaseRing n) (ChartRing i) (fullBoundaryRows i).equation) :=
  ⟨fullIdeal_chartTop i,fullChartSection_regular i⟩

theorem full_log_generator (hn : 2 ≤ n) (i : SchemeChartIndex n) :
    ∃ u : (ChartRing i)ˣ,
      ((atlas n).ρ i (algebraMap _ (ChartRing i) (fullBoundaryRows i).equation) *
        (((logWeight n).tensor diagonalWeight).bundle n).frame i * chartEmbedding i u) •
        genericLogVolume n = (atlas n).volume i (regularDifferentialBasis i) := by
  obtain ⟨u,hu⟩ := (full_log_presentation hn).2 i
  change volumeCoefficient i * reducedCoefficient i * diagonalCoefficient i *
    ((logWeight n).tensor diagonalWeight).pivot i * chartEmbedding i u = genericMarks n at hu
  refine ⟨u,?_⟩
  change (chartEmbedding i (algebraMap _ (ChartRing i) (fullBoundaryRows i).equation) * _ * _) • _ = _
  rw [ProjectiveWeight.bundle_frame,atlas_volume,genericLogVolume,genericVolume_eq_smul_chartBasis i,
    smul_smul,smul_smul,full_rows_equation,map_mul,map_mul]
  change (reducedCoefficient i * diagonalCoefficient i * ((logWeight n).tensor diagonalWeight).pivot i *
    chartEmbedding i u * (genericMarks n)⁻¹ * volumeCoefficient i) •
    exteriorPower.ιMulti _ _ (chartDifferentialBasis i) = _
  have he : reducedCoefficient i * diagonalCoefficient i * ((logWeight n).tensor diagonalWeight).pivot i *
      chartEmbedding i u * ((genericMarks n)⁻¹ * volumeCoefficient i) = 1 := by
    calc
      _ = (volumeCoefficient i * reducedCoefficient i * diagonalCoefficient i *
        ((logWeight n).tensor diagonalWeight).pivot i * chartEmbedding i u) * (genericMarks n)⁻¹ := by ac_rfl
      _ = 1 := by rw [hu,mul_inv_cancel₀ (genericMarks_ne n)]
  rw [mul_assoc _ (genericMarks n)⁻¹,he,one_smul]


theorem full_log_canonical (hn : 2 ≤ n) :
    (atlas n).IsLogCanonical (((logWeight n).tensor diagonalWeight).bundle n).frame (fullIdeal n) := by
  refine ⟨genericLogVolume n,?_,fun i => ?_⟩
  · let : IsIntegral (scheme n) := integral hn
    obtain ⟨i,_⟩ := (atlas n).cover (Classical.arbitrary (scheme n))
    obtain ⟨u,hu⟩ := full_log_generator hn i
    intro h
    rw [h,smul_zero,atlas_volume] at hu
    have he := congrArg (chartVolumeCoordinate i) hu
    rw [map_zero,chartVolumeCoordinate_basis] at he
    exact zero_ne_one he
  · obtain ⟨u,hu⟩ := full_log_generator hn i
    exact ⟨_,regularDifferentialBasis i,u,full_atlas_equation i,hu⟩

theorem full_crossings (n : ℕ) [NeZero n] :
    HasCrossingCharts (W := scheme n) (Set.range (fullIdeal n).subschemeι) n := by
  rw [full_range]
  intro x
  have hx : x ∈ ⨆ i, schemeChart n i := by rw [schemeChart_cover]; exact trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have he := (fullBoundaryRows i).local_equation (chartDenominator i) (chartDenominator_ne i)
    ((chartMap i) ⁻¹' fullSupport n) (full_chart_equation i)
  exact ⟨_,_,chartMap i,chartMap_open i,by rw [chartMap_range]; exact hi,he.1,he.2,
    fun P _ => (fullBoundaryRows i).crossings P⟩

end SelmerRank.HigherRecord
