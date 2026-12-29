import SelmerRank.HigherBetaOrbit
import SelmerRank.HigherArchUnfold
import SelmerRank.AdelicOrbitMass

/-! Unfold a single rational orbit with a prescribed archimedean
representative, then sum over the finite-adelic classes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MulAction MeasureTheory Set
open scoped Classical ENNReal Pointwise
namespace SelmerRank.HigherSiegel
open HigherBetaOrbit
variable {G A X Y : Type} [Group G] [Group A] [MulAction G X] [MulAction A Y]
    (φ : G →* A) (hi : Function.Injective φ) (j : X → Y) (hj : Function.Injective j)
    (he : ∀ g x, j (g • x) = φ g • j x)
    [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A]
    (μ : Measure A) [SMulInvariantMeasure A A μ]
    (r : Y) [Finite (stabilizer A r)] (x : X) (u : A) (hu : u • r = j x)
    (W : Set A) (hW : MeasurableSet W)

include hi hj he hu hW in
theorem fixed_orbit (Γ : Subgroup G) [Countable (Γ.map φ)] (F : Set A)
    (hF : IsFundamentalDomain (Γ.map φ) F μ)
    (P : X → Prop) (hP : ∀ g : Γ, ∀ y, P y → P (g • y))
    [Countable (IntegralOrbitQuotient Γ x P)] :
    (∫⁻ g in F, ∑' y : IntegralOrbitPoint (G:=G) x P, weightOf r (j y.val) g W ∂μ) =
      μ W⁻¹ * ∑' o : IntegralOrbitQuotient Γ x P,
        (Nat.card (stabilizer Γ o.out.val):ℝ≥0∞)⁻¹ := by
  let Q := IntegralOrbitQuotient Γ x P
  have hx (o : Q) : ∃ a : A, a • r = j o.out.val := by
    obtain ⟨g,hg⟩ := o.out.property.1
    change g • x = o.out.val at hg
    refine ⟨φ g*u,?_⟩
    rw [mul_smul,hu,←he,hg]
  choose a ha using hx
  let e (o : Q) : MulAction.orbit (Γ.map φ) (a o • r) ≃ MulAction.orbit Γ o.out.val :=
    (Set.equivOfEq (congrArg (MulAction.orbit (Γ.map φ)) (ha o))).trans
      (orbitEquiv Γ φ hi j hj he o.out.val).symm
  let E := (Equiv.sigmaCongrRight e).trans (orbitPoints Γ x P hP)
  have hE (o : Q) (z : MulAction.orbit (Γ.map φ) (a o • r)) :
      j (E ⟨o,z⟩).val = z.val := by
    change j (e o z).val = _
    let t := Set.equivOfEq (congrArg (MulAction.orbit (Γ.map φ)) (ha o))
    let v := orbitEquiv Γ φ hi j hj he o.out.val
    change (v (v.symm (t z))).val = z.val
    rw [Equiv.apply_symm_apply]
    rfl
  rw [total_integral _ μ hF hW r a E (fun y => j y.val) hE]
  congr 1
  apply tsum_congr
  intro o
  rw [ha,←Nat.card_congr (stabEquiv Γ φ hi j hj he o.out.val).toEquiv]

section Mass
variable {L V I : Type} [Group L] [MulAction L V] [Fintype I]
variable (ψ : G →* L) (U : Subgroup L) (β : I → L) (m : X → V) (P : V → Prop)
  (F : I → Set A) (hF : ∀ i, IsFundamentalDomain ((betaSubgroup ψ U (β i)).map φ) (F i) μ)
  (hP : ∀ i, ∀ g : betaSubgroup ψ U (β i), ∀ y, P (β i • m y) → P (β i • m (g • y)))
  [∀ i, Countable ((betaSubgroup ψ U (β i)).map φ)]
  [Finite (BetaIntegralOrbits ψ U x m P β)]

include hi hj he hu hW hF hP in
theorem class_integral (w : ℝ≥0∞) :
    w * (∑ i, ∫⁻ g in F i, ∑' y : IntegralOrbitPoint (G:=G) x (fun a => P (β i • m a)),
      weightOf r (j y.val) g W ∂μ) =
      μ W⁻¹ * (w * ∑' o : BetaIntegralOrbits ψ U x m P β,
        (Nat.card (stabilizer (betaSubgroup ψ U (β o.1)) o.2.out.val):ℝ≥0∞)⁻¹) := by
  let Q := fun i => IntegralOrbitQuotient (betaSubgroup ψ U (β i)) x (fun a => P (β i • m a))
  let : ∀ i, Finite (Q i) := fun i =>
    Finite.of_injective (fun a : Q i => (⟨i,a⟩ : BetaIntegralOrbits ψ U x m P β))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have eq (i : I) :
      (∫⁻ g in F i, ∑' y : IntegralOrbitPoint (G:=G) x (fun a => P (β i • m a)),
        weightOf r (j y.val) g W ∂μ) =
        μ W⁻¹ * ∑' o : Q i, (Nat.card (stabilizer (betaSubgroup ψ U (β i)) o.out.val):ℝ≥0∞)⁻¹ :=
    fixed_orbit φ hi j hj he μ r x u hu W hW _ (F i) (hF i) _ (hP i)
  simp_rw [eq]
  rw [←Finset.mul_sum,ENNReal.tsum_sigma',tsum_fintype,mul_left_comm]

omit [Fintype I] in
theorem mass_cast [Finite (stabilizer G x)] (w : ℝ) (hw : 0 ≤ w)
    (hm : w * ∑ᶠ o : BetaIntegralOrbits ψ U x m P β,
      (1:ℝ) / Nat.card (stabilizer (betaSubgroup ψ U (β o.1)) o.2.out.val) =
        (1:ℝ) / Nat.card (stabilizer G x)) :
    ENNReal.ofReal w * (∑' o : BetaIntegralOrbits ψ U x m P β,
      (Nat.card (stabilizer (betaSubgroup ψ U (β o.1)) o.2.out.val):ℝ≥0∞)⁻¹) =
      (Nat.card (stabilizer G x):ℝ≥0∞)⁻¹ := by
  let : Fintype (BetaIntegralOrbits ψ U x m P β) := Fintype.ofFinite _
  have hpos : 0 < (Nat.card (stabilizer G x):ℝ) := by exact_mod_cast Nat.card_pos
  have h := congrArg ENNReal.ofReal hm
  rw [ENNReal.ofReal_mul hw,finsum_eq_sum_of_fintype,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div] at h
  rw [tsum_fintype,←h]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  let T := stabilizer (betaSubgroup ψ U (β o.1)) o.2.out.val
  let S := stabilizer G o.2.out.val
  let : Finite S := Finite.of_equiv _ (stabilizerEquivStabilizerOfOrbitRel
    (show orbitRel G X o.2.out.val x from o.2.out.property.1)).symm.toEquiv
  let : Finite T := Finite.of_injective (fun t : T => (⟨t.val.val,t.property⟩ : S))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun s : S => s.val) h)))
  have hpos' : 0 < (Nat.card T:ℝ) := by exact_mod_cast Nat.card_pos
  change (Nat.card T:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/(Nat.card T:ℝ))
  rw [ENNReal.ofReal_div_of_pos hpos',ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

end Mass

end SelmerRank.HigherSiegel
