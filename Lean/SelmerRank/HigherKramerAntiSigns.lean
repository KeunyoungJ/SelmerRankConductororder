import SelmerRank.HigherKramerHalfSigns
import SelmerRank.HigherKramerAntiFormula

/-! The final arithmetic residual is restricted to cubics
that split over the base field. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def TameRationalSplitResidual : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      TameRamifiedDatum hC v p a r →
      ¬ ((∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) ∧
        (∀ z : LocalField v, z^2 ≠ 3*r^2+(p.1:LocalField v))) →
      ¬ (localValuation v (3*r^2+(p.1:LocalField v)) = 1 ∧
        localValuation v (-3*r^2-4*(p.1:LocalField v)) < 1 ∧
        (∃ z : LocalField v, z^2 = -3*r^2-4*(p.1:LocalField v))) →
      (∃ z : LocalField v, z^2 = -3*r^2-4*(p.1:LocalField v)) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

def TameAntiSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r : LocalField v),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (_h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      TameRamifiedDatum hC v p a r →
      ¬ ((∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) ∧
        (∀ z : LocalField v, z^2 ≠ 3*r^2+(p.1:LocalField v))) →
      ¬ (localValuation v (3*r^2+(p.1:LocalField v)) = 1 ∧
        localValuation v (-3*r^2-4*(p.1:LocalField v)) < 1 ∧
        (∃ z : LocalField v, z^2 = -3*r^2-4*(p.1:LocalField v))) →
      (∀ z : LocalField v, z^2 ≠ -3*r^2-4*(p.1:LocalField v)) →
      (∃ t : LocalField v, -3*r^2-4*(p.1:LocalField v) = (finiteUnitsMap v a).val*t^2) →
      (∃ z : LocalField v, z^2 = 3*r^2+(p.1:LocalField v)) →
      let x := if localValuation v r = 1 then r else r/(finiteUnitsMap v a).val
      let A := if localValuation v r = 1 then (p.1:LocalField v) else (p.1:LocalField v)/(finiteUnitsMap v a).val^2
      (if ∃ u : LocalField v, u^2 = 3*x^2+A ∧ ∃ m : LocalField v, m^2 = 3*x+2*u then (1:ZMod 2) else 0) =
        R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
          normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

theorem kramer_anti_signs (hL : TameAntiSign R) (hR : TameRationalSplitResidual R) :
    TameSplitResidual R := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro r h hd h₁ h₂ hn
  by_cases hD : ∃ z : F, z^2 = -3*r^2-4*(p.1:F)
  · exact hR v p a r h hd h₁ h₂ hD
  push Not at hD
  have hC : ∃ z : F, z^2 = 3*r^2+(p.1:F) := by
    by_contra! he
    exact h₁ ⟨hD,he⟩
  let L := QuadraticField (finiteUnitsMap v a) h
  let i := algebraMap F L
  let u := quadraticRoot (finiteUnitsMap v a) h
  obtain ⟨z,hz⟩ := hn
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut (finiteUnitsMap v a) h
  have hs : (σ z)^2 = z^2 := by rw [←map_pow,hz,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs|hs
  · obtain ⟨t,ht⟩ := hilbert_fixed_field _ h σ hσ _ hs
    exact (hD t (i.injective (by rw [map_pow,ht,hz]))).elim
  have hq : σ (z/u) = z/u := by
    rw [map_div₀,hs,show σ u = -u from quadraticRoot_aut_neg _ h σ hσ,neg_div_neg_eq]
  obtain ⟨t,ht⟩ := hilbert_fixed_field _ h σ hσ _ hq
  have ht' : -3*r^2-4*(p.1:F) = (finiteUnitsMap v a).val*t^2 := i.injective (by
    rw [map_mul,map_pow,ht,←quadraticRoot_sq _ h,←mul_pow,
      mul_div_cancel₀ _ (quadraticRoot_ne_zero _ h),hz])
  have hh := kramer_anti_formula v (kramer_tame_six v hd.2.2.2.1) a hd.2.2.1 h p hd.1 hd.2.1
    r t hd.2.2.2.2.2.1 ht' hC
  dsimp only at hh
  have hh' := hL v p a r h hd h₁ h₂ hD ⟨t,ht'⟩ hC
  dsimp only at hh'
  rw [hh,←hh']
  split <;> split <;> simp_all

end SelmerRank.HigherRecord

