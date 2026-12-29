import SelmerRank.ExactOrbitUnfolding
import SelmerRank.HigherWindowActual
import SelmerRank.HigherWindowMeasurable

/-! Window multiplicities for a disjoint union of rational orbits.
The full-domain identity and the bound by a point count use the
same section and the same subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory MulAction Set NumberField
open scoped Classical ENNReal Pointwise NumberField
namespace SelmerRank.HigherSiegel
section Orbit
variable {G X : Type} [Group G] [MulAction G X]

def weightOf (r f : X) (g : G) (W : Set G) : ℝ≥0∞ :=
  (Nat.card (stabilizer G r):ℝ≥0∞)⁻¹ * windowMultiplicity r f g W

theorem weightOf_le_one (r f : X) [Finite (stabilizer (G) r)]
    (g : G) (W : Set (G)) :
    weightOf r f g W ≤ 1 := by
  let E := {h : G // h ∈ W ∧ f = g • (h • r)}
  let T := stabilizer G r
  by_cases he : Nonempty E
  · let h := he.some
    let φ : E → T := fun x => ⟨h.val⁻¹*x.val,by
      rw [mem_stabilizer_iff,mul_smul]
      have he' : x.val • r = h.val • r :=
        (MulAction.injective g) (x.property.2.symm.trans h.property.2)
      rw [he',inv_smul_smul]⟩
    have hi : Function.Injective φ := fun _ _ h' =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h'))
    have hc : (Nat.card E:ℝ≥0∞) ≤ Nat.card T := by exact_mod_cast Nat.card_le_card_of_injective φ hi
    change (Nat.card T:ℝ≥0∞)⁻¹ * (Nat.card E:ℝ≥0∞) ≤ 1
    have ht : (Nat.card T:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=T)).ne'
    exact (mul_le_mul' le_rfl hc).trans_eq (ENNReal.inv_mul_cancel ht (by simp))
  · let : IsEmpty E := not_nonempty_iff.mp he
    change _ * (Nat.card E:ℝ≥0∞) ≤ 1
    simp

theorem weightOf_support (r f : X) (g : G) (W : Set G)
    (hw : weightOf r f g W ≠ 0) : ∃ w ∈ W, f = g • (w • r) := by
  let E := {h : G // h ∈ W ∧ f = g • (h • r)}
  have he : Nonempty E := by
    by_contra h
    let : IsEmpty E := not_nonempty_iff.mp h
    apply hw
    change _ * (Nat.card E:ℝ≥0∞) = 0
    simp
  exact ⟨he.some.val,he.some.property.1,he.some.property.2⟩

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem weightOf_measurable (r : X) [Finite (stabilizer G r)] (u : G)
    (W : Set G) (hW : MeasurableSet W) :
    Measurable (fun g => weightOf r (u • r) g W) := by
  let : Fintype (stabilizer G r) := Fintype.ofFinite _
  unfold weightOf
  simp_rw [windowMultiplicity_eq]
  apply Measurable.const_mul
  exact Measurable.tsum fun s =>
    (measurable_const.indicator hW).comp ((measurable_inv.mul_const u).mul_const s.val)

variable (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [SMulInvariantMeasure G G μ]
    {F W : Set G} (hF : IsFundamentalDomain Γ F μ) (hW : MeasurableSet W)
    (r : X) [Finite (stabilizer G r)]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Countable Γ] [Finite (stabilizer G r)] in
theorem orbit_weight (u : G) (g : G) :
    (∑' x : MulAction.orbit Γ (u • r), weightOf r x.val g W) = normalizedOrbitMultiplicity Γ r u W g := by
  rw [normalizedOrbitMultiplicity,←ENNReal.tsum_mul_left]
  rfl

include hF hW in
theorem orbit_integral (u : G) :
    (∫⁻ g in F, ∑' x : MulAction.orbit Γ (u • r), weightOf r x.val g W ∂μ) =
      μ W⁻¹ / (Nat.card (stabilizer Γ (u • r)):ℝ≥0∞) := by
  let : Finite (stabilizer G (u • r)) :=
    Finite.of_equiv _ (stabilizerEquivStabilizerOfOrbitRel
      (show orbitRel G X r (u • r) from ⟨u⁻¹,inv_smul_smul u r⟩)).toEquiv
  let : Finite (stabilizer Γ (u • r)) := Finite.of_injective
    (fun a : stabilizer Γ (u • r) => (⟨a.val.val,a.property⟩ : stabilizer G (u • r)))
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun a : stabilizer G (u • r) => a.val) he)))
  simp_rw [orbit_weight Γ r]
  exact normalizedOrbitMultiplicity_integral Γ μ hF r u W hW

theorem orbit_measurable (u : G) (hW : MeasurableSet W) :
    Measurable (fun g => ∑' x : MulAction.orbit Γ (u • r), weightOf r x.val g W) := by
  let : Countable (MulAction.orbit Γ (u • r)) := (Set.countable_range _).to_subtype
  apply Measurable.tsum
  intro x
  obtain ⟨γ,hγ⟩ := x.property
  have hx : x.val = ((γ:G)*u) • r := by rw [mul_smul]; exact hγ.symm
  rw [hx]
  exact weightOf_measurable r _ W hW

include hF hW in
theorem total_integral {I Y : Type} [Countable I] (u : I → G)
    (e : (Σ i, MulAction.orbit Γ (u i • r)) ≃ Y) (f : Y → X)
    (he : ∀ i x, f (e ⟨i,x⟩) = x.val) :
    (∫⁻ g in F, ∑' y, weightOf r (f y) g W ∂μ) =
      μ W⁻¹ * ∑' i, (Nat.card (stabilizer Γ (u i • r)):ℝ≥0∞)⁻¹ := by
  have hsum (g : G) :
      (∑' y, weightOf r (f y) g W) =
        ∑' i, ∑' x : MulAction.orbit Γ (u i • r), weightOf r x.val g W := by
    rw [←e.tsum_eq,ENNReal.tsum_sigma']
    simp only [he]
  simp_rw [hsum]
  rw [lintegral_tsum (fun i => (orbit_measurable Γ r (u i) hW).aemeasurable)]
  simp_rw [orbit_integral Γ μ hF hW r,div_eq_mul_inv,ENNReal.tsum_mul_left]

end Orbit
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [MulAction (Arch G) (Vectors K d)]

omit [∀ v, TopologicalSpace (G v)] in
theorem total_bound (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hact : ∀ g f, g • f = action L g f)
    (P : (Fin d → K) → Prop) (r : Vectors K d) [Finite (stabilizer (Arch G) r)]
    (W : Set (Arch G)) (H t : ℝ) (hr : ∀ v i, ‖r v i‖ ≤ H * height K t)
    (g : Arch G) :
    (∑' x : {x // P x}, weightOf r (embed x.val) g W) ≤ tally L P W H t g := by
  refine ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ => zero_le) (fun x => ?_) ENNReal.summable
  by_cases h : weightOf r (embed x.val) g W = 0
  · rw [h]
    exact zero_le
  obtain ⟨w,hw,he⟩ := weightOf_support _ _ _ _ h
  have hx : Translate L W H t g x.val := ⟨w,hw,r,hr,by rw [he,hact,hact]⟩
  rw [ite_eq_left (And.intro x.property hx)]
  exact weightOf_le_one _ _ _ _

variable [MeasurableSpace (Arch G)] [MeasurableMul₂ (Arch G)] [MeasurableInv (Arch G)]

def archSum (P : (Fin d → K) → Prop) (r : Vectors K d)
    (W : Set (Arch G)) (g : Arch G) :=
  ∑' x : {x // P x}, weightOf r (embed x.val) g W

omit [∀ v, TopologicalSpace (G v)] in
theorem body_split (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hact : ∀ g f, g • f = action L g f)
    (P : (Fin d → K) → Prop) (r : Vectors K d) [Finite (stabilizer (Arch G) r)]
    (H t : ℝ) (hr : ∀ v i, ‖r v i‖ ≤ H * height K t)
    (Γ : Subgroup (Arch G)) [Countable Γ] (μ : Measure (Arch G)) [SMulInvariantMeasure (Arch G) (Arch G) μ]
    (F S W : Set (Arch G)) (hF : IsFundamentalDomain Γ F μ)
    (hS : MeasurableSet S) (hW : MeasurableSet W)
    {I : Type} [Countable I] (u : I → Arch G)
    (e : (Σ i, MulAction.orbit Γ (u i • r)) ≃ {x // P x})
    (he : ∀ i x, embed (e ⟨i,x⟩).val = x.val) :
    let M := μ W⁻¹ * ∑' i, (Nat.card (stabilizer Γ (u i • r)):ℝ≥0∞)⁻¹
    let A := ∫⁻ g in F ∩ S, archSum P r W g ∂μ
    A ≤ M ∧ M ≤ A + (∫⁻ g in F \ S, tally L P W H t g ∂μ) := by
  have h := total_integral Γ μ hF hW r u e (fun x => embed x.val) he
  dsimp only
  rw [←h,←lintegral_inter_add_sdiff _ F hS]
  exact ⟨le_add_of_nonneg_right zero_le,add_le_add_right (lintegral_mono (total_bound L hact P r W H t hr)) _⟩

end SelmerRank.HigherSiegel
