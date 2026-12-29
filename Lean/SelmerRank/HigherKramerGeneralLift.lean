import SelmerRank.HigherGoodReduction
import SelmerRank.QuarticLowDiscSolubility
import SelmerRank.GoodRamifiedNorm

/-! Lifting a residue point on a general equation with an additional quadratic term. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix MvPolynomial WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A

theorem kramer_general_affine_lift (j a b : A) (x y : k) (h : y^2=x^3+φ j*x^2+φ a*x+φ b)
    (hs : 3*x^2+2*φ j*x+φ a ≠ 0 ∨ 2*y ≠ 0) :
    ∃ X₀ Y₀ : A, φ X₀=x ∧ φ Y₀=y ∧ Y₀^2=X₀^3+j*X₀^2+a*X₀+b := by
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=A) x
  obtain ⟨w,hw⟩ := IsLocalRing.residue_surjective (R:=A) y
  rcases hs with hx|hy
  · let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ => X 0 ^ 3 + C j * X 0 ^ 2 + C a * X 0 + C b
    have he (i : Fin 1) : w^2 - eval (fun _ => u) (p i) ∈ localResidueIdeal v 1 := by
      rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
      simp [p,hw,hu,h]
    obtain ⟨z,hz,hf⟩ := regularPolynomial_local_lift v p (fun _ => u) (fun _ => w^2) he (by
      rw [Matrix.det_fin_one]
      have hx' : 3*x^2+φ j*(2*x)+φ a ≠ 0 := fun e => hx (by linear_combination e)
      simpa [p,hu] using hx')
    have hz₀ := hz 0
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at hz₀
    exact ⟨z 0,w,hz₀.trans hu,hw,by simpa [p] using (hf 0).symm⟩
  · let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ => X 0 ^ 2
    have he (i : Fin 1) : u^3 + j*u^2 + a*u + b - eval (fun _ => w) (p i) ∈ localResidueIdeal v 1 := by
      rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
      simp [p,hw,hu,h]
    obtain ⟨z,hz,hf⟩ := regularPolynomial_local_lift v p (fun _ => w) (fun _ => u^3+j*u^2+a*u+b) he (by
      rw [Matrix.det_fin_one]
      simpa [p,hw] using hy)
    have hz₀ := hz 0
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at hz₀
    exact ⟨u,z 0,hu,hz₀.trans hw,by simpa [p] using hf 0⟩

local notation "L" => LocalField v
local instance kramerGeneralLiftChar (w : FinitePrime K) : CharZero (LocalField w) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (W : WeierstrassCurve (LocalIntegers v)) [W.IsElliptic]
local notation "E" => W.map (ValuationSubring.subtype (LocalIntegers v))
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map (ValuationSubring.subtype (LocalIntegers v))))

include W in
theorem kramer_general_reduction_surjective (ha : W.a₁=0) (hb : W.a₃=0) : Function.Surjective (pointReduction A W) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have h₀ : y^2=x^3+φ W.a₂*x^2+φ W.a₄*x+φ W.a₆ := by
      simpa [Affine.equation_iff,WeierstrassCurve.map,ha,hb] using h.1
    have h' := h
    rw [Affine.nonsingular_iff'] at h'
    have hs : 3*x^2+2*φ W.a₂*x+φ W.a₄ ≠ 0 ∨ 2*y ≠ 0 := by
      simpa [WeierstrassCurve.map,ha,zero_sub,neg_ne_zero,-neg_add_rev,hb] using h'.2
    obtain ⟨u,w,hu,hw,he⟩ := kramer_general_affine_lift v W.a₂ W.a₄ W.a₆ x y h₀ hs
    have h₁ : W.toAffine.Equation u w := by
      simpa [Affine.equation_iff,ha,hb] using he
    have hn : (E).toAffine.Nonsingular (u:L) (w:L) :=
      Affine.equation_iff_nonsingular.mp (h₁.map (A).subtype)
    obtain ⟨_,hQ⟩ := pointReduction_some_integral A W hn u.property w.property
    refine ⟨.some _ _ hn,hQ.trans ?_⟩
    exact Affine.Point.some.injEq .. |>.mpr ⟨hu,hw⟩

end SelmerRank.HigherRecord
