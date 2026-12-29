import SelmerRank.HigherBodySupport
import SelmerRank.HigherNormalizedApprox

/-! An upper bound on the compact body by a single weighted sum on
the beta lattice. An orbit can be omitted from the original family,
since the majorant is nonnegative. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField MeasureTheory Set MulAction Matrix
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
  {I Q : Type} [Fintype I] [Fintype Q]
  {G : InfinitePlace K → Type} [∀ v, Group (G v)] [MulAction (Arch G) (Vectors K d)]
  {R : Type} [Group R] [MulAction R (Fin d → K)]

theorem weighted_body (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hact : ∀ g f, g • f = action L g f)
    [MeasurableSpace (Arch G)] [MeasurableMul₂ (Arch G)] [MeasurableInv (Arch G)]
    (μ : Measure (Arch G)) (F S : Q → Set (Arch G))
    (hS : ∀ q, NullMeasurableSet (F q ∩ S q) μ)
    (W : Set (Arch G)) (hW : MeasurableSet W) (H t : ℝ)
    (P : Q → (Fin d → K) → Prop) (T : Q → Finset (Fin d → K))
    (hs : ∀ q, ∀ g ∈ S q, ∀ y, P q y → Translate L W H t g y → y ∈ T q)
    (x : I → Fin d → K) (r : I → Vectors K d) (w : I → ℝ≥0∞)
    (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit R (x j) → i = j)
    [∀ i, Finite (stabilizer (Arch G) (r i))]
    (Φ : Q → (Fin d → K) → Arch G → ℝ≥0∞)
    (hΦ : ∀ i q y, y ∈ MulAction.orbit R (x i) → P q y → ∀ g,
      w i * weightOf (r i) (embed y) g W ≤ Φ q y g) :
    bodyMass μ F S w (fun i q g => ∑' y : IntegralOrbitPoint (G:=R) (x i) (P q),
      weightOf (r i) (embed y.val) g W) ≤
      ∑ q, ∫⁻ g in F q ∩ S q, ∑ y ∈ T q, Φ q y g ∂μ := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  unfold bodyMass
  refine Finset.sum_le_sum fun q _ => ?_
  let f := fun i (g : Arch G) => ∑' y : IntegralOrbitPoint (G:=R) (x i) (P q),
    weightOf (r i) (embed y.val) g W
  have hm (i : I) : Measurable (f i) :=
    Measurable.tsum fun y => weight_measurable_all (r i) (embed y.val) W hW
  change (∑ i, w i * ∫⁻ g in F q ∩ S q, f i g ∂μ) ≤ _
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [← lintegral_finsetSum (f:=fun i g => w i * f i g) _
    (fun i _ => measurable_const.mul (hm i))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ (hS q)] with g hg
  let b := fun y : Fin d → K => if y ∈ T q then Φ q y g else 0
  have he : ∑' y, b y = ∑ y ∈ T q, Φ q y g := by
    rw [tsum_eq_sum (s:=T q) (fun y hy => ite_eq_right hy)]
    exact Finset.sum_congr rfl fun y hy => ite_eq_left hy
  rw [←he,←tsum_fintype (L:=.unconditional I) (f:=fun i => w i * f i g)]
  let a := fun z : Σ i, IntegralOrbitPoint (G:=R) (x i) (P q) =>
    w z.1 * weightOf (r z.1) (embed z.2.val) g W
  have ha : (∑' i, w i * f i g) = ∑' z, a z := by
    rw [ENNReal.tsum_sigma']
    exact tsum_congr fun i => ENNReal.tsum_mul_left.symm
  rw [ha]
  refine ENNReal.summable.tsum_le_tsum_of_inj _ (shell_injective x (P q) hdis)
    (fun _ _ => zero_le) (fun z => ?_) ENNReal.summable
  obtain ⟨i,y⟩ := z
  change w i * weightOf (r i) (embed y.val) g W ≤ b y.val
  by_cases h : weightOf (r i) (embed y.val) g W = 0
  · rw [h,mul_zero]
    exact zero_le
  obtain ⟨a,ha,he⟩ := weightOf_support _ _ _ _ h
  have ht : Translate L W H t g y.val := ⟨a,ha,r i,hr i,by rw [he,hact,hact]⟩
  rw [show b y.val = _ from ite_eq_left (hs q g hg.2 _ y.property.2 ht)]
  exact hΦ i q _ y.property.1 y.property.2 g

end SelmerRank.HigherSiegel
