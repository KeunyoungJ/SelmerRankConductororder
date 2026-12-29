import SelmerRank.HigherWeilOrbitAtlas
import SelmerRank.HigherWeilLocalIntegral
import SelmerRank.HigherWeilLocalFactor
import SelmerRank.QuarticLocalInvariantBase

/-! The normalized local invariant pushforward in levels four and five.
The analytic statement uses local sections through the specified orbits.
Minimization appears as an integral change of variables condition. The
cardinalities of the soluble classes and their stabilizers enter only in
the last step with Mattuck's formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Matrix
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilDisintegration
open HigherWeilNormalized HigherWeilLocalIntegral HigherWeilGluing
open HigherWeilOrbitAtlas HigherWeilRepresentation HigherWeilArrivalMeasure
open HigherWeilPatchVolume WeilPairAction HigherSiegel HigherWeilCorrection

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "Z" => Fin 2 → F
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

def Through {d : ℕ} (p : (Fin d → F) → (Z)) (S : Set (Fin d → F)) : Prop :=
  ∀ x ∈ S, ∃ σ : (Z) → Fin d → F, σ (p x) = x ∧
    ∀ᶠ z in 𝓝 (p x), σ z ∈ S ∧ StrictSection v p σ z

section Four
open QuadricWeilLocal QuadricLocalHaar QuadricWeilCalibration

theorem four_push (S : Set (Fin 20 → F))
    (hS : ∀ g x, x ∈ S → (four F).act g x ∈ S)
    (hr : ∀ x ∈ S, regular (invFour x))
    (hi : ∀ x ∈ S, IntegralChange v (four F) quadricDiscriminant x)
    (hs : Through v invFour S) :
    IsOpen S ∧ Measurable (weight invFour (label v (four F)) (orbitWeight v (four F)) S) ∧
      ((weighted v (four F) (groupU v)).restrict S).map invFour =
        (ENNReal.ofReal ‖(sectionJacobian : F)‖ * ENNReal.ofReal (groupVolume v)) •
          (localFieldVectorHaar v 2).withDensity
            (weight invFour (label v (four F)) (orbitWeight v (four F)) S) := by
  refine pushforward v (four F) (groupU v) (groupU_compact v)
    (ENNReal.ofReal (groupVolume v)) (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
    ENNReal.ofReal_ne_top four_matrix four_act (four_mass v) invFour
    (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair
      (331776:F) 191102976).measurable invFour_act S hS
    (fun x hx => four_finite v _ (hr x hx))
    (fun x hx => arrival_four v x (discr_four x (hr x hx)) (hi x hx)) ?_
  intro x hx
  obtain ⟨σ,hxσ,hσ⟩ := hs x hx
  refine ⟨σ,hxσ,hσ.mono ?_⟩
  intro z hz
  exact ⟨hz.2.at_point v,hz.1,hz.2.2.choose_spec.continuousAt,four_around v σ z hz.2⟩

end Four

section Five
open PfaffianWeilLocal PfaffianLocalHaar PfaffianWeilSection
variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

include hInv in
theorem five_push (S : Set (Fin 50 → F))
    (hS : ∀ g x, x ∈ S → (five F).act g x ∈ S)
    (hr : ∀ x ∈ S, regular ((invFive hD N₀) x))
    (hi : ∀ x ∈ S, IntegralChange v (five F) pfaffianDiscriminant x)
    (hs : Through v (invFive hD N₀) S) :
    IsOpen S ∧ Measurable (weight (invFive hD N₀) (label v (five F)) (orbitWeight v (five F)) S) ∧
      ((weighted v (five F) (groupU v)).restrict S).map (invFive hD N₀) =
        (ENNReal.ofReal ‖(sectionJacobian : F)‖ * ENNReal.ofReal (groupVolume v)) •
          (localFieldVectorHaar v 2).withDensity
            (weight (invFive hD N₀) (label v (five F)) (orbitWeight v (five F)) S) := by
  refine pushforward v (five F) (groupU v) (groupU_compact v)
    (ENNReal.ofReal (groupVolume v)) (ENNReal.ofReal_pos.mpr (groupVolume_pos v)).ne'
    ENNReal.ofReal_ne_top five_matrix five_act (five_mass v) (invFive hD N₀)
    (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀)
      (1296:F) 46656).measurable (invFive_act hInv hD N₀) S hS
    (fun x hx => five_finite v hInv hD N₀ _ (hr x hx))
    (fun x hx => arrival_five v hInv x (discr_five hD N₀ x (hr x hx)) (hi x hx)) ?_
  intro x hx
  obtain ⟨σ,hxσ,hσ⟩ := hs x hx
  refine ⟨σ,hxσ,hσ.mono ?_⟩
  intro z hz
  exact ⟨hz.2.at_point v,hz.1,hz.2.2.choose_spec.continuousAt,five_around v hInv hD N₀ σ z hz.2⟩

end Five

section Calibration
open HigherWeilIntegralWeight HigherWeilMultiplicity HigherWeilLocalFactor

variable {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)

def Comparison (p : (Fin d → F) → (Z)) (S : Set (Fin d → F)) (r : ℕ) (B : Set (Z)) : Prop :=
  ∀ z ∈ B, ∃ h : regular z,
    letI := quarticLocalShortCurve_elliptic v z h
    Nat.card (HigherWeilGluing.fiber p (label v C) S z) =
      Nat.card (DivisionQuotient (quarticLocalShortCurve v z).toAffine.Point r) ∧
    ∀ x ∈ S, p x = z → stab v C x = Nat.card (Torsion v (quarticLocalShortCurve v z) r)

theorem calibrated (p : (Fin d → F) → (Z)) (hp : Measurable p)
    (S : Set (Fin d → F)) (hS : MeasurableSet S)
    (r : ℕ) (hr : r ≠ 0) (J : ℚ)
    (h : ((weighted v C U).restrict S).map p =
      (ENNReal.ofReal ‖(J : F)‖ * ENNReal.ofReal (representationGoodFactor (primeNorm v) r)) •
        (localFieldVectorHaar v 2).withDensity (weight p (label v C) (orbitWeight v C) S))
    (hM : MattuckInput K) (B : Set (Z)) (hB : MeasurableSet B)
    (hc : Comparison v C p S r B) :
    (∫⁻ x in (S ∩ p ⁻¹' B) ∩ {x | localVectorIntegral v x},
      (M v C U x)⁻¹ ∂localFieldVectorHaar v d) =
        ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) * localFieldVectorHaar v 2 B := by
  let a := ENNReal.ofReal ‖(J : F)‖ * ENNReal.ofReal (representationGoodFactor (primeNorm v) r)
  let w := weight p (label v C) (orbitWeight v C) S
  have h₁ := congrArg (fun μ : Measure (Z) => μ B) h
  rw [Measure.map_apply hp hB,Measure.restrict_apply (hB.preimage hp),inter_comm,weighted,
    withDensity_apply _ (hS.inter (hB.preimage hp)),
    Measure.restrict_restrict (hS.inter (hB.preimage hp)),Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ hB] at h₁
  have he (z) (hz : z ∈ B) : a * w z = ENNReal.ofReal (HigherWeilLocalFactor.finite J r v) := by
    obtain ⟨hrz,hcard,hstab⟩ := hc z hz
    let := quarticLocalShortCurve_elliptic v z hrz
    let s := fun o : HigherWeilGluing.fiber p (label v C) S z => stab v C (Quotient.out o.val)
    have hs (o : HigherWeilGluing.fiber p (label v C) S z) : s o = Nat.card (Torsion v (quarticLocalShortCurve v z) r) := by
      obtain ⟨q,x,⟨hx,hxz⟩,rfl⟩ := o
      let := C.action
      obtain ⟨g,hg⟩ := (label_eq v C (Quotient.out (label v C x)) x).mp (Quotient.out_eq _)
      exact (Nat.card_congr (MulAction.stabilizerEquivStabilizer
        (g:=g) (a:=x) hg.symm).toEquiv).symm.trans (hstab x hx hxz)
    exact orbit_factor v (quarticLocalShortCurve v z) J hM r hr s hcard hs
  rw [h₁]
  change a * (∫⁻ z in B, w z ∂localFieldVectorHaar v 2) = _
  rw [← lintegral_const_mul' a _ (by unfold a; finiteness),setLIntegral_congr_fun hB he,
    lintegral_const,Measure.restrict_apply_univ]

end Calibration

section Four
open QuadricWeilLocal QuadricWeilCalibration HigherWeilMultiplicity

theorem four_mass (S : Set (Fin 20 → F))
    (hS : ∀ g x, x ∈ S → (four F).act g x ∈ S)
    (hr : ∀ x ∈ S, regular (invFour x))
    (hi : ∀ x ∈ S, IntegralChange v (four F) quadricDiscriminant x)
    (hs : Through v invFour S)
    (hM : MattuckInput K) (B : Set (Z)) (hB : MeasurableSet B)
    (hc : Comparison v (four F) invFour S 4 B) :
    (∫⁻ x in (S ∩ invFour ⁻¹' B) ∩ {x | localVectorIntegral v x},
      (M v (four F) (groupU v) x)⁻¹ ∂localFieldVectorHaar v 20) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 4 v) *
        localFieldVectorHaar v 2 B := by
  obtain ⟨ho,_,he⟩ := four_push v S hS hr hi hs
  exact calibrated v (four F) (groupU v) invFour
    (HigherWeilInvariantJet.continuous_pair quadricDeltaStarInvariantPair
      (331776:F) 191102976).measurable S ho.measurableSet 4 (by decide) sectionJacobian he hM B hB hc

end Four

section Five
open PfaffianWeilLocal PfaffianWeilSection HigherWeilMultiplicity

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

include hInv in
theorem five_mass (S : Set (Fin 50 → F))
    (hS : ∀ g x, x ∈ S → (five F).act g x ∈ S)
    (hr : ∀ x ∈ S, regular ((invFive hD N₀) x))
    (hi : ∀ x ∈ S, IntegralChange v (five F) pfaffianDiscriminant x)
    (hs : Through v (invFive hD N₀) S)
    (hM : MattuckInput K) (B : Set (Z)) (hB : MeasurableSet B)
    (hc : Comparison v (five F) (invFive hD N₀) S 5 B) :
    (∫⁻ x in (S ∩ (invFive hD N₀) ⁻¹' B) ∩ {x | localVectorIntegral v x},
      (M v (five F) (groupU v) x)⁻¹ ∂localFieldVectorHaar v 50) =
      ENNReal.ofReal (HigherWeilLocalFactor.finite sectionJacobian 5 v) *
        localFieldVectorHaar v 2 B := by
  obtain ⟨ho,_,he⟩ := five_push v hInv hD N₀ S hS hr hi hs
  exact calibrated v (five F) (groupU v) (invFive hD N₀)
    (HigherWeilInvariantJet.continuous_pair (pfaffianActualInvariantPair hD N₀)
      (1296:F) 46656).measurable S ho.measurableSet 5 (by decide) sectionJacobian he hM B hB hc

end Five

end SelmerRank.HigherWeilDisintegration
