import SelmerRank.HigherOrbitCount
import SelmerRank.HigherArchWindowInvariant

/-! Integrate a moving finite set of bad points. The bound for its large
bad ideals is a point count. For the remaining points each rational
invariant pair contributes a finite collection of arithmetic orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.HigherRecord

variable {G R X V Y : Type} [Group G] [MulAction G V] [Group R] [MulAction R X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [SMulInvariantMeasure G G μ]
    {F : Set G} (hF : IsFundamentalDomain Γ F μ)

include hF in
theorem point_orbit_average {O : Type} [Finite O] (r : O → V) (u : O → G)
    (W : Set G) (hW : MeasurableSet W) (M : ℝ≥0∞)
    (hs : ∀ o, Finite (stabilizer G (r o)) ∧ (Nat.card (stabilizer G (r o)):ℝ≥0∞) ≤ M)
    (φ : Y → V) (hφ : Function.Injective φ)
    (Z : Type) (z : Y → Z) (hz : Function.Injective z)
    (L : Set Z) (hL : L.Finite) (S : G → Finset Y)
    (h : ∀ g ∈ F, ∀ y ∈ S g, z y ∈ L ∨ ∃ o, φ y ∈ MulAction.orbit Γ (u o • r o) ∧
      ∃ w ∈ W, φ y = g • (w • r o)) :
    ∃ E : G → ℝ≥0∞, Measurable E ∧ (∀ g ∈ F, ((S g).card:ℝ≥0∞) ≤ E g) ∧
      (∫⁻ g in F, E g ∂μ) ≤ (L.ncard:ℝ≥0∞)*μ F + (Nat.card O:ℝ≥0∞)*M*μ W⁻¹ := by
  let : Fintype O := Fintype.ofFinite _
  let (o : O) : Finite (stabilizer G (r o)) := (hs o).1
  let (o : O) : Fintype (stabilizer G (r o)) := Fintype.ofFinite _
  let f (o : O) (g : G) := ∑ s : stabilizer G (r o), ∑' γ : Γ,
    (orbitWindow (r o) (u o) W s).indicator (fun _ => (1:ℝ≥0∞)) (γ • g)
  have hm (o : O) (s : stabilizer G (r o)) : MeasurableSet (orbitWindow (r o) (u o) W s) :=
    hW.inv.const_smul _
  have hf (o : O) : Measurable (f o) :=
    Finset.measurable_sum _ fun s _ => Measurable.tsum fun γ =>
      (measurable_const.indicator (hm o s)).comp (measurable_const_smul γ)
  refine ⟨fun g => (L.ncard:ℝ≥0∞) + ∑ o, f o g,
    measurable_const.add (Finset.measurable_sum _ fun o _ => hf o),?_,?_⟩
  · intro g hg
    let P := (S g).filter (fun y => z y ∈ L)
    let Q := (S g).filter (fun y => z y ∉ L)
    have hP : P.card ≤ L.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hL]
      rw [←Finset.card_image_iff.mpr (show Set.InjOn z (P : Set Y) from hz.injOn)]
      apply Finset.card_le_card
      intro t ht
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
      exact hL.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
    have hQ (y : ↥Q) := (h g hg y.val (Finset.mem_filter.mp y.property).1).resolve_left
      (Finset.mem_filter.mp y.property).2
    choose i hi hw using hQ
    have hcard := card_le_orbitWindowCount_sum Γ Q r u (fun y => φ y.val)
      (hφ.comp Subtype.val_injective) i g W hi hw
    rw [←Finset.card_filter_add_card_filter_not (s:=S g) (p:=fun y => z y ∈ L),Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr hP) (hcard.trans (Finset.sum_le_sum fun o _ => orbitWindowCount_le Γ _ _ _ _))
  · rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
      lintegral_finsetSum _ (fun o _ => hf o),Nat.card_eq_fintype_card]
    apply add_le_add_right
    calc
      _ ≤ ∑ _ : O, M*μ W⁻¹ := by
        apply Finset.sum_le_sum
        intro o _
        have ho := fundamentalDomain_orbit_upper μ hF (fun (_ : Unit) (s : stabilizer G (r o)) =>
          orbitWindow (r o) (u o) W s) (fun _ s => hm o s) (μ W⁻¹)
          (fun _ s => (measure_smul μ _ _).le) (f o) (fun g _ => by simp [f])
        have hso := (hs o).2
        rw [Nat.card_eq_fintype_card] at hso
        exact le_trans (by simpa using ho) (mul_le_mul_left hso _)
      _ = _ := by simp [mul_assoc]

include hF in
theorem pair_orbit_average (Δ : Subgroup R) (J : Type) (s : Finset J) (P : J → X → Prop)
    (A : ℝ)
    (hP : ∀ j ∈ s, Finite (modelOrbits Δ (P j)) ∧ (Nat.card (modelOrbits Δ (P j)):ℝ) ≤ A)
    (r : J → V) (M : ℝ≥0∞)
    (hs : ∀ j ∈ s, Finite (stabilizer G (r j)) ∧ (Nat.card (stabilizer G (r j)):ℝ≥0∞) ≤ M)
    (W : Set G) (hW : MeasurableSet W)
    (φ : X → V) (hφ : Function.Injective φ)
    (hm : ∀ x y, x ∈ MulAction.orbit Δ y → φ x ∈ MulAction.orbit Γ (φ y))
    (hrep : ∀ j ∈ s, ∀ x, P j x → φ x ∈ MulAction.orbit G (r j))
    (p : Y → X) (hp : Function.Injective p)
    (Z : Type) (z : Y → Z) (hz : Function.Injective z)
    (L : Set Z) (hL : L.Finite) (S : G → Finset Y)
    (h : ∀ g ∈ F, ∀ y ∈ S g, z y ∈ L ∨ ∃ j ∈ s, P j (p y) ∧ ∃ w ∈ W, φ (p y) = g • (w • r j)) :
    ∃ E : G → ℝ≥0∞, Measurable E ∧ (∀ g ∈ F, ((S g).card:ℝ≥0∞) ≤ E g) ∧
      (∫⁻ g in F, E g ∂μ) ≤ (L.ncard:ℝ≥0∞)*μ F + (s.card:ℝ≥0∞)*ENNReal.ofReal A*M*μ W⁻¹ := by
  let O (j : ↥s) := modelOrbits Δ (P j.val)
  let (j : ↥s) : Finite (O j) := (hP j.val j.property).1
  let r' (o : Σ j, O j) := r o.1.val
  have he (o : Σ j, O j) : ∃ u : G, u • r' o = φ o.2.out.val :=
    hrep o.1.val o.1.property _ o.2.out.property
  choose u hu using he
  obtain ⟨E,hE,hcE,hh⟩ := point_orbit_average Γ μ hF r' u W hW M (fun o => hs o.1.val o.1.property)
    (φ ∘ p) (hφ.comp hp) Z z hz L hL S (by
      intro g hg y hy
      refine (h g hg y hy).imp id ?_
      rintro ⟨j,hj,hp',hw⟩
      let a : O ⟨j,hj⟩ := Quotient.mk _ ⟨p y,hp'⟩
      let o : Σ j, O j := ⟨⟨j,hj⟩,a⟩
      refine ⟨o,?_,hw⟩
      rw [hu]
      have ha := Quotient.exact (Quotient.out_eq a)
      change a.out.val ∈ MulAction.orbit Δ (p y) at ha
      exact hm _ _ (MulAction.mem_orbit_symm.mp ha))
  have hc : (Nat.card (Σ j, O j):ℝ) ≤ (s.card:ℝ)*A := by
    rw [Nat.card_sigma,Nat.cast_sum]
    refine (Finset.sum_le_sum (fun j _ => (hP j.val j.property).2)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hc' := ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at hc'
  exact ⟨E,hE,hcE,hh.trans (add_le_add_right (mul_le_mul_left (mul_le_mul_left hc' M) _) _)⟩

end SelmerRank.HigherRecord
