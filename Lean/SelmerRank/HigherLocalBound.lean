import SelmerRank.HigherLocalComparison

/-! Comparing soluble orbits with the local division quotient only
requires an injection for the upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherLocalComparison
open WeilPairAction HigherWeilNormalized HigherWeilOrbitAtlas HigherWeilIntegralWeight
open HigherWeilDisintegration HigherWeilLocalFactor
variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    (v : FinitePrime K)
    (C : Chart (LocalField v) N G m n k d)
    (p : (Fin d → LocalField v) → (Fin 2 → LocalField v))
    (S : Set (Fin d → LocalField v)) (r : ℕ) (z : Fin 2 → LocalField v)

def Bound (B : Set (Fin 2 → LocalField v)) : Prop :=
  ∀ z ∈ B, ∃ h : regular z,
    letI := quarticLocalShortCurve_elliptic v z h
    Nonempty (HigherWeilGluing.fiber p (label v C) S z ↪
      DivisionQuotient (quarticLocalShortCurve v z).toAffine.Point r) ∧
    ∀ x ∈ S, p x = z → stab v C x = Nat.card (Torsion v (quarticLocalShortCurve v z) r)

theorem orbit_density_bound (J : ℚ) (hM : MattuckInput K) (hr : r ≠ 0)
    (B : Set (Fin 2 → LocalField v)) (hc : Bound v C p S r B) (hz : z ∈ B) :
    ENNReal.ofReal ‖(J : LocalField v)‖ * ENNReal.ofReal (representationGoodFactor (primeNorm v) r) *
      HigherWeilGluing.weight p (label v C) (orbitWeight v C) S z ≤
      ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) := by
  obtain ⟨hrz,⟨i⟩,hst⟩ := hc z hz
  let := quarticLocalShortCurve_elliptic v z hrz
  let E := quarticLocalShortCurve v z
  let Q := DivisionQuotient E.toAffine.Point r
  let s : Q → ℕ := fun _ => Nat.card (Torsion v E r)
  rw [← orbit_factor v E J hM r hr s rfl (fun _ => rfl)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine ENNReal.summable.tsum_le_tsum_of_inj i i.injective (fun _ _ => zero_le) (fun o => ?_) ENNReal.summable
  obtain ⟨_,x,⟨hx,hxz⟩,rfl⟩ := o
  rw [weight_label,hst x hx hxz]


theorem normalized_density {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (B : Set Y)
    (hB : MeasurableSet B) (a k : ℝ≥0∞) (hk : k ≠ 0) (hk' : k ≠ ⊤)
    (w : Y → ℝ≥0∞) (hw : Measurable w)
    (h : ∀ z ∈ B, a * w z ≤ k) :
    ∃ f : Y → ℝ≥0∞, Measurable f ∧ (∀ z, f z ≤ 1) ∧ (∀ z ∉ B, f z = 0) ∧
      (a • ν.withDensity w).restrict B = k • ν.withDensity f := by
  let f := B.indicator fun z => a * w z / k
  have hm : Measurable f := ((measurable_const.mul hw).div_const k).indicator hB
  refine ⟨f,hm,fun z => ?_,fun z hz => Set.indicator_of_notMem hz _,?_⟩
  · by_cases hz : z ∈ B
    · rw [show f z = _ from Set.indicator_of_mem hz _]
      exact (ENNReal.div_le_iff hk hk').mpr (by rw [one_mul]; exact h z hz)
    · rw [show f z = _ from Set.indicator_of_notMem hz _]
      exact zero_le
  · ext A hA
    rw [Measure.restrict_apply hA,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      withDensity_apply _ (hA.inter hB),withDensity_apply _ hA,← lintegral_const_mul _ hw,
      ← lintegral_const_mul _ hm]
    have he : (fun z => k * f z) = B.indicator (fun z => a * w z) := by
      funext z
      by_cases hz : z ∈ B
      · rw [show f z = _ from Set.indicator_of_mem hz _,Set.indicator_of_mem hz,
          ENNReal.mul_div_cancel hk hk']
      · simp [f,hz]
    rw [he,lintegral_indicator hB,Measure.restrict_restrict hB,Set.inter_comm]

theorem calibrated_density
    (J : ℚ) (hJ : J ≠ 0) (hr : r ≠ 0) (hM : MattuckInput K)
    (B : Set (Fin 2 → LocalField v)) (hB : MeasurableSet B) (hc : Bound v C p S r B)
    (ν : Measure (Fin 2 → LocalField v))
    (hw : Measurable (HigherWeilGluing.weight p (label v C) (orbitWeight v C) S)) :
    ∃ f : (Fin 2 → LocalField v) → ℝ≥0∞, Measurable f ∧ (∀ z, f z ≤ 1) ∧
      (∀ z ∉ B, f z = 0) ∧
      ((ENNReal.ofReal ‖(J : LocalField v)‖ * ENNReal.ofReal (representationGoodFactor (primeNorm v) r)) •
        ν.withDensity (HigherWeilGluing.weight p (label v C) (orbitWeight v C) S)).restrict B =
      ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) • ν.withDensity f :=
  normalized_density ν B hB _ _ (ENNReal.ofReal_pos.mpr (finite_pos hJ hr v)).ne'
    ENNReal.ofReal_ne_top _ hw (fun z hz => orbit_density_bound v C p S r z J hM hr B hc hz)

end SelmerRank.HigherLocalComparison
