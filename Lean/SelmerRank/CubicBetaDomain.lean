import SelmerRank.CubicSectionOrbit

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {K : Type} [Field K] [NumberField K]

/-- Reduction data attached to one arbitrary finite adelic twist. -/
structure BetaDomain (β : CubicFiniteAdeles K) where
  D : Finset (GL (Fin 3) K)
  Ω : Set (CubicArchGroup K)
  C : Subgroup (CubicArchGroup K)
  F : Set (CubicArchGroup K)
  compact : IsCompact Ω
  upper : Ω ⊆ (parabolic K : Set (CubicArchGroup K))
  compactC : IsCompact (C : Set (CubicArchGroup K))
  rows : CompactRows C
  cover : covered D Ω C F
  measurable : MeasurableSet F
  domain : IsFundamentalDomain (cubicBetaArchGroup β) F (cubicArchHaarMeasure K)
  finite : cubicArchHaarMeasure K F ≠ ⊤

theorem betaDomain_nonempty (hO : CubicOrrSiegelCoverInput K) (β : CubicFiniteAdeles K) :
    Nonempty (BetaDomain β) := by
  obtain ⟨D,Ω,C,hc,hΩ,hk,hC,F,hF,hm,hfd,hfin⟩ := cubicBetaArchGroup_reduced_domain hO β
  exact ⟨⟨D,Ω,C,F,hc,hΩ,hk,hC,hF,hm,hfd,hfin⟩⟩

variable {β : CubicFiniteAdeles K} (b : BetaDomain β)

theorem BetaDomain.volume_pos : 0 < cubicArchHaarMeasure K b.F := by
  let : Countable (cubicBetaArchGroup β) := cubicBetaArchGroup_countable β
  exact pos_iff_ne_zero.mpr (b.domain.measure_ne_zero (NeZero.ne _))

def BetaDomain.body (T : ℝ) := b.F ∩ reducedBody b.D b.Ω b.C T

theorem BetaDomain.body_measurable (T : ℝ) : MeasurableSet (b.body T) :=
  b.measurable.inter (reducedBody_measurable _ _ _ b.compact b.compactC T)

theorem BetaDomain.tail_volume :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T, 0 < T →
      cubicArchHaarMeasure K (b.F \ b.body T) ≤ ENNReal.ofReal (M*T⁻¹) := by
  obtain ⟨M,hM,h⟩ := reducedBody_volume b.D b.Ω b.C b.compact b.upper b.compactC b.rows
  refine ⟨M,hM,fun T hT => (measure_mono ?_).trans (h b.F b.cover T hT)⟩
  exact fun _ hg => ⟨hg.1,fun h => hg.2 ⟨hg.1,h⟩⟩

theorem BetaDomain.body_bound (W : Set (CubicArchGroup K)) (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, ∀ g ∈ b.body T, ∀ w ∈ W,
      ∀ (f : ArchSpace K) (R : ℝ), 0 ≤ R → (∀ v l, ‖(f v).coordinates l‖ ≤ R) →
        ∀ v l, ‖((archAct g (archAct w f)) v).coordinates l‖ ≤ B*R*T^6 := by
  obtain ⟨B,hB,h⟩ := reducedBody_action b.D b.Ω W b.C b.compact b.upper b.compactC hW
  exact ⟨B,hB,fun T g hg => h T g hg.2⟩

/-- No support in the rational section orbit. This estimate is uniform in
the scale, cutoff, and weights, including all finite congruence restrictions. -/
theorem BetaDomain.tail_weighted (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (W : Set (CubicArchGroup K)) (hW : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (Z T : ℝ), 0 < Z → 0 < T →
      ∀ w : CubicArchGroup K → TernaryCubic K → ℝ≥0∞,
      (∀ g ∈ b.F \ b.body T, ∀ f, w g f ≠ 0 →
        w g f ≤ 1 ∧ WindowSupport W H Z g f ∧ BetaIntegral β f ∧
          ternaryCubicDiscriminant f.coordinates ≠ 0 ∧ ¬f.SectionEquivalent) →
      (∫⁻ g in b.F \ b.body T, ∑' f, w g f ∂cubicArchHaarMeasure K) ≤
        ENNReal.ofReal (M * Z^(5/6:ℝ) * T⁻¹) := by
  choose a ha using fun γ : b.D => betaIntegral_denominator β γ.val
  obtain ⟨M,hM,h⟩ := reducedBody_weighted b.D b.Ω W b.C b.compact b.upper b.compactC
    b.rows hW (fun γ _ => a γ) H hH
  refine ⟨M,hM,?_⟩
  intro Z T hZ hT w hw
  have he : b.F \ b.body T = b.F \ reducedBody b.D b.Ω b.C T :=
    Set.ext fun _ => ⟨fun hg => ⟨hg.1,fun h => hg.2 ⟨hg.1,h⟩⟩,fun hg => ⟨hg.1,fun h => hg.2 h.2⟩⟩
  rw [he] at hw ⊢
  apply h b.F b.measurable b.cover (fun _ _ => 1) Z T hZ hT w
  intro g hg f hf
  obtain ⟨hw',hs,hi,hd,hf'⟩ := hw g hg f hf
  exact ⟨hw',hs,fun γ => ⟨(TernaryCubic.all_cuspGood_iff_nonsection v hInv f hd).mpr hf' γ.val,
    ha γ f hi⟩⟩

end SelmerRank.CubicSiegel
