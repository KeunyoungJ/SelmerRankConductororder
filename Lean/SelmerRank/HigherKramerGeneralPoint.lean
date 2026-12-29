import SelmerRank.HigherKramerLift
import SelmerRank.HigherGoodNorm

/-! Surjectivity of good reduction over a quadratic extension with
nonsquare residue parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerGeneralPointChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
local notation "L" => QuadraticField d h
variable (B : ValuationSubring (QuadraticField d h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField d h)) = LocalIntegers v)
local notation "T" => IsLocalRing.ResidueField B
local notation "g" => kramerResidueMap v d h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "f" => kramerIntegralMap v d h B hB

include hB in
theorem kramer_general_point_lift (a : A) (ha : (a:F) = d.val) (hn : ¬IsSquare (φ a))
    (j b c : A) (x y : T) (he : y^2=x^3+(g) (φ j)*x^2+(g) (φ b)*x+(g) (φ c))
    (hs : 3*x^2+2*(g) (φ j)*x+(g) (φ b) ≠ 0 ∨ 2*y ≠ 0) :
    ∃ P Q : B, ψ P = x ∧ ψ Q = y ∧ Q^2=P^3+(f) j*P^2+(f) b*P+(f) c := by
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=B) x
  obtain ⟨w,hw⟩ := IsLocalRing.residue_surjective (R:=B) y
  have hres (t : A) : ψ ((f) t) = (g) (φ t) := rfl
  rcases hs with hx|hy
  · obtain ⟨z,hz,hz'⟩ := kramer_lift_simple v d h B hB a ha hn 1 j b
      (w^2-(f) c) x (by rw [map_sub,map_pow,hw,he,hres]; simp) (by simpa using hx)
    exact ⟨z,w,hz,hw,by simp at hz'; linear_combination -hz'⟩
  · obtain ⟨z,hz,hz'⟩ := kramer_lift_simple v d h B hB a ha hn 0 1 0
      (u^3+(f) j*u^2+(f) b*u+(f) c) y (by rw [map_add,map_add,map_add,map_pow,map_mul,map_pow,map_mul,hu,hres,hres,hres]; simpa using he)
      (by simpa using hy)
    exact ⟨u,z,hu,hz,by simpa using hz'⟩

include hB in
theorem kramer_general_point_surjective (a : A) (ha : (a:F) = d.val) (hn : ¬IsSquare (φ a))
    (W : WeierstrassCurve A) [W.IsElliptic] (h₁ : W.a₁=0) (h₃ : W.a₃=0) :
    Function.Surjective (pointReduction B (W.map (f))) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y hw =>
    have hres (t : A) : ψ ((f) t) = (g) (φ t) := rfl
    have h₀ : y^2=x^3+(g) (φ W.a₂)*x^2+(g) (φ W.a₄)*x+(g) (φ W.a₆) := by
      simpa [Affine.equation_iff,WeierstrassCurve.map,h₁,h₃,hres] using hw.1
    have h' := hw
    rw [Affine.nonsingular_iff'] at h'
    have hs : 3*x^2+2*(g) (φ W.a₂)*x+(g) (φ W.a₄) ≠ 0 ∨ 2*y ≠ 0 := by
      simpa [WeierstrassCurve.map,h₁,h₃,zero_sub,neg_ne_zero,-neg_add_rev,hres] using h'.2
    obtain ⟨u,w,hu,hw',he⟩ := kramer_general_point_lift v d h B hB a ha hn W.a₂ W.a₄ W.a₆ x y h₀ hs
    have h₁ : (W.map (f)).toAffine.Equation u w := by
      simpa [Affine.equation_iff,WeierstrassCurve.map,h₁,h₃] using he
    have h₂ : ((W.map (f)).map B.subtype).toAffine.Nonsingular (u:L) (w:L) :=
      Affine.equation_iff_nonsingular.mp (h₁.map B.subtype)
    obtain ⟨_,hQ⟩ := pointReduction_some_integral B (W.map (f)) h₂ u.property w.property
    refine ⟨.some _ _ h₂,hQ.trans ?_⟩
    exact Affine.Point.some.injEq .. |>.mpr ⟨hu,hw'⟩

end SelmerRank.HigherRecord


