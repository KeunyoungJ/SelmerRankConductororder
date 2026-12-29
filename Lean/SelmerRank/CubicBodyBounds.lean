import SelmerRank.CubicBodyDiscrepancy
import SelmerRank.CubicArchSectionMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set SelmerRank.CubicSiegel
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.CubicPoint
variable {K : Type} [Field K] [NumberField K]

def cubicBodyCutoff (K : Type) [Field K] [NumberField K] (Z ρ : ℝ) : ℝ :=
  Z^(ρ/(6*(Module.finrank ℚ K:ℝ)))

theorem cubicBodyCutoff_pos (Z ρ : ℝ) (hZ : 0 < Z) : 0 < cubicBodyCutoff K Z ρ :=
  Real.rpow_pos_of_pos hZ _

theorem cubicBodyPointBox_finite (q : CubicAdelicClass K) (R : ℝ) (hR : 0 ≤ R) :
    {x : CubicBodyPoint q | ∀ i, ‖cubicMixedCoeffs x.val i‖ ≤ R}.Finite := by
  let U := Metric.closedBall (0 : Fin 10 → mixedSpace K) R
  let L : Set (Fin 10 → mixedSpace K) := cubicCoefficientLattice q
  have hf : (U ∩ L).Finite := by
    unfold L
    rw [←cubicCoefficientBasis_span]
    exact ZSpan.setFinite_inter (cubicCoefficientBasis q) Metric.isBounded_closedBall
  let f := fun x : CubicBodyPoint q => cubicMixedCoeffs x.val
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (cubicMixedCoeffs_injective h)
  apply (hf.preimage hi.injOn).subset
  intro x hx
  refine ⟨?_,(cubicCoefficientLattice_mem q _).mpr ⟨x.val,x.property,rfl⟩⟩
  change dist (cubicMixedCoeffs x.val) 0 ≤ R
  rw [dist_zero_right,pi_norm_le_iff_of_nonneg hR]
  exact hx

def cubicMixedArch (y : Fin 10 → mixedSpace K) : ArchSpace K :=
  fun v => TernaryCubic.ofCoordinates (fun i => QuarticPoint.archCompletionOfMixed v (y i))

omit [NumberField K] in
theorem cubicMixedArch_rational (f : TernaryCubic K) :
    cubicMixedArch (cubicMixedCoeffs f) = archEmbed f := by
  funext v
  simp only [cubicMixedArch,cubicMixedCoeffs,QuarticPoint.archCompletionOfMixed_rational,archEmbed]

theorem cubicMixedArch_bound (y : Fin 10 → mixedSpace K) (R : ℝ)
    (h : ∀ v i, ‖(cubicMixedArch y v).coordinates i‖ ≤ R) (i : Fin 10) : ‖y i‖ ≤ R := by
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [←QuarticPoint.archCompletionOfMixed_norm]
  simpa only [cubicMixedArch,TernaryCubic.coordinates_ofCoordinates] using h v i

/-- The cutoff in the actual rank-two body uses the sixth power of the
torus bound. This estimate also covers nonrational points in the volume term. -/
theorem cubicBetaBody_mixed_box (q : CubicAdelicClass K) (b : BetaDomain (cubicAdelicNormalizedBeta q))
    (W : Set (CubicArchGroup K)) (hW : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Z ρ : ℝ), 1 ≤ Z → ∀ g ∈ b.body (cubicBodyCutoff K Z ρ),
      ∀ y, (∃ w ∈ W, ∃ r : ArchSpace K,
        (∀ v i, ‖(r v).coordinates i‖ ≤ H*Z^(1/(12*(Module.finrank ℚ K:ℝ)))) ∧
        cubicMixedArch y = archAct g (archAct w r)) →
      ∀ i, ‖y i‖ ≤ R * Z^(cubicBoxExponent K ρ) := by
  obtain ⟨B,hB,h⟩ := b.body_bound W hW
  refine ⟨max 1 (B*H),le_max_left _ _,?_⟩
  intro Z ρ hZ g hg y hy
  have hz := zero_lt_one.trans_le hZ
  obtain ⟨w,hw,r,hr,he⟩ := hy
  apply cubicMixedArch_bound
  intro v i
  rw [he]
  apply (h _ g hg w hw r _ (by positivity) hr v i).trans
  unfold cubicBodyCutoff cubicBoxExponent
  rw [←Real.rpow_mul_natCast hz.le,show (ρ/(6*(Module.finrank ℚ K:ℝ)))*(6:ℕ) =
    ρ/(Module.finrank ℚ K:ℝ) by push_cast; ring,
    show (1/12+ρ)/(Module.finrank ℚ K:ℝ) = 1/(12*(Module.finrank ℚ K:ℝ)) +
      ρ/(Module.finrank ℚ K:ℝ) by ring,Real.rpow_add hz]
  rw [←mul_assoc, mul_assoc (B*H)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem cubicBetaBody_box (q : CubicAdelicClass K) (b : BetaDomain (cubicAdelicNormalizedBeta q))
    (W : Set (CubicArchGroup K)) (hW : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Z ρ : ℝ), 1 ≤ Z → ∀ g ∈ b.body (cubicBodyCutoff K Z ρ),
      ∀ f, WindowSupport W H Z g f → ∀ i,
        ‖cubicMixedCoeffs f i‖ ≤ R * Z^(cubicBoxExponent K ρ) := by
  obtain ⟨R,hR,h⟩ := cubicBetaBody_mixed_box q b W hW H hH
  refine ⟨R,hR,?_⟩
  intro Z ρ hZ g hg f hf
  apply h Z ρ hZ g hg
  rw [cubicMixedArch_rational]
  exact hf

theorem cubicBetaBody_support_finite (q : CubicAdelicClass K) (b : BetaDomain (cubicAdelicNormalizedBeta q))
    (W : Set (CubicArchGroup K)) (hW : IsCompact W) (H : ℝ) (hH : 0 < H)
    (Z ρ : ℝ) (hZ : 1 ≤ Z) (g : CubicArchGroup K) (hg : g ∈ b.body (cubicBodyCutoff K Z ρ)) :
    {x : CubicBodyPoint q | WindowSupport W H Z g x.val ∧
      ternaryCubicDiscriminant x.val.coordinates ≠ 0}.Finite := by
  obtain ⟨R,hR,h⟩ := cubicBetaBody_box q b W hW H hH
  have hz := zero_lt_one.trans_le hZ
  have hr := zero_lt_one.trans_le hR
  exact (cubicBodyPointBox_finite q (R * Z^(cubicBoxExponent K ρ)) (by positivity)).subset
    (fun x hx => h Z ρ hZ g hg x.val hx.1)


variable {P D : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

theorem cubicBetaBody_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ) (hc : 6 ≤ c)
    (q : CubicAdelicClass K) (b : BetaDomain (cubicAdelicNormalizedBeta q))
    (W : Set (CubicArchGroup K)) (hW : IsCompact W) (H δ : ℝ) (hH : 0 < H) (hδ : 0 < δ)
    (hsmall : δ*(2*c*10+3:ℕ) < cubicLatticeSaving K/2)
    (F : (P × (Fin 10 → mixedSpace K)) × D → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z ρ : ℝ) (hZ : 1 ≤ Z), 0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
      ∀ (g : CubicArchGroup K) (hg : g ∈ b.body (cubicBodyCutoff K Z ρ)),
      ∀ (u : CubicBodyLabels K c → ℝ) (t : CubicBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      (∀ l y, (∃ d, F ((t l,y),d)) → ∃ w ∈ W, ∃ r : ArchSpace K,
        (∀ v i, ‖(r v).coordinates i‖ ≤ H*Z^(1/(12*(Module.finrank ℚ K:ℝ)))) ∧
        cubicMixedArch y = archAct g (archAct w r)) →
      (∀ l f, (∃ d, F ((t l,cubicMixedCoeffs f),d)) → ternaryCubicDiscriminant f.coordinates ≠ 0) →
      let A := (cubicBetaBody_support_finite q b W hW H hH Z ρ hZ g hg).toFinset
      |(∑ x ∈ A, cubicBodyTruncated a S c F u t q (Z^δ) x) -
        cubicBodyCylinderMain a S c F u t q (Z^δ)| ≤ C * Z^(5/6-cubicLatticeSaving K/2) := by
  obtain ⟨R,hR,hbox⟩ := cubicBetaBody_mixed_box q b W hW H hH
  obtain ⟨C,hC,h⟩ := cubicBodyTruncated_discrepancy a S c q hBW hInv hc R δ hR hδ hsmall F hF
  refine ⟨C,hC,?_⟩
  intro Z ρ hZ hρ hρ' g hg u t hu hwin hd A
  apply h Z ρ hZ hρ hρ' u t A hu
  · exact fun x hx => ((Set.Finite.mem_toFinset _).mp hx).2
  · intro x p d hx
    apply (Set.Finite.mem_toFinset _).mpr
    refine ⟨?_,hd p x.val ⟨d,hx⟩⟩
    have he := hwin p _ ⟨d,hx⟩
    rw [cubicMixedArch_rational] at he
    exact he
  · exact fun p y hy => hbox Z ρ hZ g hg y (hwin p y hy)

end SelmerRank.CubicPoint
