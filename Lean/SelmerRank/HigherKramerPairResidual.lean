import SelmerRank.HigherKramerRootResidual

/-! At additive reduction and even order of the pair
discriminant, one of the two explicit root arguments applies. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem kramer_root_residual (hC : LocalConductorInput K) (H : TameRootResidual hC) :
    TameRootDimension hC := by
  intro v p a
  let F := LocalField v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv hc
  rintro ⟨r,hr⟩
  by_cases hu : localValuation v (p.1:F) = 1 ∨
      ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F))
  · exact H v p a h hd hp he hv hc r hr hu
  push Not at hu
  have ha : localValuation v (p.1:F) < 1 := lt_of_le_of_ne p.1.property hu.1
  have hv' := kramer_tame_six v hv
  have hF : localForm v p ≠ 0 := by
    intro hz
    rw [localEquation_disc,localDiscriminant,hz,mul_zero] at hd
    exact hd rfl
  have hf : localForm v p ∈ localResidueIdeal v 1 := by
    by_contra hz
    rw [localConductor_tame_primitive hC v p hv' hp hF,ite_eq_right hz] at hc
    exact hc rfl
  have hB := kramer_additive_small v p hv' hf ha
  have h₁ := kramer_root_small v _ _ r ha hB hr
  have hD : -3*r^2-4*(p.1:F) ≠ 0 := by
    intro hh
    apply hd
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = 0
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    linear_combination 16*(3*r^2+(p.1:F))^2*hh
  rcases kramer_pair_square_class v hv' a he h _ hD hu.2 with ⟨u,hu'⟩|⟨u,hu₀,hu'⟩
  · let x := (-r+u)/2
    let y := (-r-u)/2
    have hx : x^3+(p.1:F)*x+(p.2:F) = 0 := by
      unfold x
      linear_combination hr + (u-3*r)/8*hu'
    have hy : y^3+(p.1:F)*y+(p.2:F) = 0 := by
      unfold y
      linear_combination hr + (-u-3*r)/8*hu'
    have hu₀ : u ≠ 0 := fun hz => hD (by rw [←hu',hz]; simp)
    have hxy : x ≠ y := by
      intro hh
      apply hu₀
      unfold x y at hh
      linear_combination hh
    have hxr : x ≠ r := by
      intro hh
      apply hd
      rw [localEquation_disc,localDiscriminant]
      change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = 0
      rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
      have hc' : 3*r^2+(p.1:F) = 0 := by
        unfold x at hh
        linear_combination hu'/4 - (u+3*r)/2*hh
      linear_combination -16*(3*r^2+(p.1:F))*(3*r^2+4*(p.1:F))*hc'
    have hyr : y ≠ r := by
      intro hh
      apply hd
      rw [localEquation_disc,localDiscriminant]
      change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = 0
      rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
      have hc' : 3*r^2+(p.1:F) = 0 := by
        unfold y at hh
        linear_combination hu'/4 + (u-3*r)/2*hh
      linear_combination -16*(3*r^2+(p.1:F))*(3*r^2+4*(p.1:F))*hc'
    exact kramer_split_additive v hC p a he h hv' hd hp hc ha x y r hx hy hr hxy hxr hyr
  · have hD' : ∀ y : F, y^2 ≠ -3*r^2-4*(p.1:F) := by
      intro y hy
      apply h (y/u)
      rw [div_pow,div_eq_iff (pow_ne_zero _ hu₀),hy,hu']
    have hC' := (kramer_isolated_order v hv' p hp r hr h₁ ha hD').resolve_right (not_not.mpr hu.2)
    exact kramer_additive_pair v hC p a he h hv' hd hp hc ha r hr hC' u hu₀ hu'

end SelmerRank.HigherRecord

