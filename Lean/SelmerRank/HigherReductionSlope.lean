import SelmerRank.HigherReductionKernel

/-! The affine slope can be characterized by two integral polynomial
relations. A nonvertical residue pair determines that slope uniquely. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (E : WeierstrassCurve L)

def slopeFactor (x y u : L) := x^2+x*u+u^2+E.a₂*(x+u)+E.a₄-E.a₁*y

theorem slope_relations (x y u v : L) (h : E.toAffine.Equation x y)
    (h' : E.toAffine.Equation u v) (hn : ¬(x=u ∧ y=E.toAffine.negY u v)) :
    let m := E.toAffine.slope x u y v
    m*(x-u) = y-v ∧ m*(y-E.toAffine.negY u v) = slopeFactor E x y u := by
  intro m
  by_cases he : x = u
  · subst u
    have hg : y ≠ E.toAffine.negY x v := fun e => hn ⟨rfl,e⟩
    have hs : y = v := Affine.Y_eq_of_Y_ne h h' rfl hg
    subst v
    rw [show m = E.toAffine.slope x x y y from rfl,Affine.slope_of_Y_ne rfl hg,div_mul_cancel₀ _ (sub_ne_zero.mpr hg)]
    simp [slopeFactor]
    ring
  have hm : m*(x-u) = y-v := by rw [show m = E.toAffine.slope x u y v from rfl,Affine.slope_of_X_ne he,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
  refine ⟨hm,?_⟩
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  rw [show m*(y-E.toAffine.negY u v)*(x-u) = (m*(x-u))*(y-E.toAffine.negY u v) by ring,
    hm,Affine.negY,slopeFactor]
  rw [Affine.equation_iff] at h h'
  linear_combination h-h'

theorem slope_unique (x y u v m : L) (h : E.toAffine.Nonsingular x y)
    (h' : E.toAffine.Nonsingular u v)
    (h₁ : m*(x-u) = y-v) (h₂ : m*(y-E.toAffine.negY u v) = slopeFactor E x y u) :
    ¬(x=u ∧ y=E.toAffine.negY u v) ∧ E.toAffine.slope x u y v = m := by
  have hn : ¬(x=u ∧ y=E.toAffine.negY u v) := by
    rintro ⟨rfl,e⟩
    rw [sub_self,mul_zero,eq_comm,sub_eq_zero] at h₁
    subst v
    rw [sub_eq_zero.mpr e,mul_zero] at h₂
    obtain ⟨_,h⟩ := (Affine.nonsingular_iff _ _).mp h
    apply h.resolve_right (not_not.mpr e)
    change E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄
    unfold slopeFactor at h₂
    linear_combination h₂
  obtain ⟨a,b⟩ := slope_relations E x y u v h.1 h'.1 hn
  refine ⟨hn,?_⟩
  by_cases he : x = u
  · exact mul_right_cancel₀ (sub_ne_zero.mpr (fun e => hn ⟨he,e⟩)) (b.trans h₂.symm)
  · exact mul_right_cancel₀ (sub_ne_zero.mpr he) (a.trans h₁.symm)

variable (A : ValuationSubring L) (W : WeierstrassCurve A)
local notation "φ" => IsLocalRing.residue A

theorem slope_integral_residue (x y u v m : A)
    (hx : (W.map φ).toAffine.Nonsingular (φ x) (φ y))
    (hu : (W.map φ).toAffine.Nonsingular (φ u) (φ v))
    (h₁ : (m:L)*((x:L)-u) = (y:L)-v)
    (h₂ : (m:L)*((y:L)-(W.map A.subtype).toAffine.negY u v) =
      slopeFactor (W.map A.subtype) x y u) :
    ¬(φ x = φ u ∧ φ y = (W.map φ).toAffine.negY (φ u) (φ v)) ∧
      (W.map φ).toAffine.slope (φ x) (φ u) (φ y) (φ v) = φ m := by
  apply slope_unique _ _ _ _ _ _ hx hu
  · have he : m*(x-u)=y-v := Subtype.ext h₁
    simpa only [map_mul,map_sub] using congrArg φ he
  · have he : m*(y-W.toAffine.negY u v) = x^2+x*u+u^2+W.a₂*(x+u)+W.a₄-W.a₁*y :=
      Subtype.ext h₂
    simpa [slopeFactor,Affine.negY] using congrArg φ he

theorem slope_pole_residue (x y u v : A) (m : L) (hm : m ∉ A)
    (h₁ : m*((x:L)-u) = (y:L)-v)
    (h₂ : m*((y:L)-(W.map A.subtype).toAffine.negY u v) =
      slopeFactor (W.map A.subtype) x y u) :
    φ x = φ u ∧ φ y = (W.map φ).toAffine.negY (φ u) (φ v) := by
  have hz : m ≠ 0 := fun e => hm (e ▸ zero_mem A)
  let s : A := ⟨m⁻¹,(A.mem_or_inv_mem m).resolve_left hm⟩
  have hs : φ s = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact (A.mem_nonunits_iff.mp ((A.inv_mem_nonunits_iff).mpr (Or.inr hm)))
  have he : x-u = s*(y-v) := by
    apply Subtype.ext
    change (x:L)-u = m⁻¹*((y:L)-v)
    rw [←h₁,inv_mul_cancel_left₀ hz]
  have hg : y-W.toAffine.negY u v = s*(x^2+x*u+u^2+W.a₂*(x+u)+W.a₄-W.a₁*y) := by
    apply Subtype.ext
    change (y:L)-(W.map A.subtype).toAffine.negY u v =
      m⁻¹*slopeFactor (W.map A.subtype) x y u
    rw [←h₂,inv_mul_cancel_left₀ hz]
  constructor
  · exact sub_eq_zero.mp (by rw [←map_sub,he,map_mul,hs,zero_mul])
  · have h := congrArg φ hg
    simpa [hs,Affine.negY,sub_eq_zero] using h

theorem slope_pole_sum (x u : A) (m : L) (hm : m ∉ A) :
    (W.map A.subtype).toAffine.addX x u m ∉ A := by
  intro he
  let w := A.valuation
  have h₁ : 1 < w m := by rw [←not_le,A.valuation_le_one_iff]; exact hm
  have h₂ : w m < w m^2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans h₁) h₁
  have h₃ : w (m^2) ≤ w m := by
    rw [show m^2 = (W.map A.subtype).toAffine.addX x u m + (W.a₂:L) + x + u -
      (W.a₁:L)*m from by rw [Affine.addX]; simp; ring]
    apply w.map_sub_le
    · exact ((A.valuation_le_one_iff _).mpr
        (add_mem (add_mem (add_mem he W.a₂.property) x.property) u.property)).trans h₁.le
    · rw [map_mul]
      exact mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₁)
  rw [map_pow] at h₃
  exact h₂.not_ge h₃


end SelmerRank.HigherRecord
