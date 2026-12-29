import SelmerRank.HigherKramerNorm
import SelmerRank.HigherKramerResidueCoordinate

/-! Lift the secant abscissa through a point whose two conjugates
have distinct reductions. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerOddSecantLiftChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable (a : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ a.val)
local notation "L" => QuadraticField a h
local notation "i" => algebraMap F L
variable (B : ValuationSubring (QuadraticField a h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField a h)) = LocalIntegers v)
local notation "f" => kramerIntegralMap v a h B hB
local notation "g" => kramerResidueMap v a h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "T" => IsLocalRing.ResidueField B

include hB in
theorem kramer_odd_secant_lift (W : WeierstrassCurve F) [W.IsShortNF] (r : F) (e : A) (he : (e:F) = 3*r)
    (σ : L ≃ₐ[F] L) (hσ : σ ≠ 1) (x y z u : B)
    (hz : σ x.val = z.val) (hu : σ (y:L) = u.val)
    (hxy : (W⁄L).toAffine.Nonsingular (x.val+i r) y.val)
    (hne : ψ x ≠ ψ z) :
    ∃ b : A, ∃ c : F, ∃ hbc : W.toAffine.Nonsingular (b.val+r) c,
      ellipticNorm W (.some _ _ hxy) = .some (b.val+r) c hbc ∧
      g (φ b) = ((ψ y-ψ u)/(ψ x-ψ z))^2-ψ x-ψ z-g (φ e) := by
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let P := Affine.Point.some (x.val+i r) y.val hxy
  let N := ellipticNorm W P
  have hs : V.toAffine.Nonsingular (σ (x.val+i r)) (σ y.val) :=
    (Affine.baseChange_nonsingular W.toAffine σ.toAlgHom.injective (x.val+i r) y.val).mpr hxy
  have hx : x.val ≠ σ x.val := fun he => hne (congrArg ψ (Subtype.ext (he.trans hz)))
  have hN : finiteExtensionPointMap W N = P + Affine.Point.some _ _ hs := by
    unfold N
    rw [ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank a h)]
    rfl
  have hx' : x.val+i r ≠ σ (x.val+i r) := by rw [map_add,σ.commutes]; exact fun h => hx (add_right_cancel h)
  obtain ⟨_,he'⟩ := shortPoint_add_formula V _ _ _ _ hxy hs hx'
  rw [show P = Affine.Point.some _ _ hxy from rfl,he'] at hN
  cases hN' : N with
  | zero =>
    rw [hN'] at hN
    exact (Affine.Point.some_ne_zero _ hN.symm).elim
  | some b c hbc =>
    rw [hN'] at hN
    have hb : i (b-r) = ((y:L)-σ y.val)^2 / ((x:L)-σ x.val)^2-x.val-σ x.val-i (e:F) := by
      have hh := (Affine.Point.some.inj hN).1
      change i b = _ at hh
      rw [map_add,σ.commutes,add_sub_add_right_eq_sub] at hh
      rw [map_sub,he,map_mul,map_ofNat,←div_pow]
      linear_combination hh
    have h₁ : IsUnit (x-z) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      (by rw [map_sub]; exact sub_ne_zero.mpr hne)
    obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp h₁
    have hq' : (q:L) = (x.val-z.val)⁻¹ := by
      have hh := congrArg B.subtype hq
      rw [map_mul,map_sub,map_one] at hh
      exact (eq_inv_of_mul_eq_one_right hh)
    let m := ((y-u)*q)^2-x-z-f e
    have hm : i (b-r) = m.val := by
      rw [hb,hz,hu,←div_pow,div_eq_mul_inv,←hq']
      rfl
    have hB' : b-r ∈ A := by
      rw [←hB]
      change i (b-r) ∈ B
      rw [hm]
      exact m.property
    obtain ⟨b',rfl⟩ : ∃ q : A, q.val+r = b := ⟨⟨b-r,hB'⟩,sub_add_cancel _ _⟩
    refine ⟨b',c,hbc,hN',?_⟩
    have hm' : f b' = m := Subtype.ext (by rw [add_sub_cancel_right] at hm; exact hm)
    change ψ (f b') = _
    rw [hm',show m = ((y-u)*q)^2-x-z-f e from rfl,map_sub,map_sub,map_sub,map_pow,map_mul,map_sub]
    have hq'' := congrArg ψ hq
    rw [map_mul,map_sub,map_one] at hq''
    rw [eq_inv_of_mul_eq_one_right hq'',div_eq_mul_inv]
    rfl

theorem kramer_odd_residue_coordinate {E : Type} [Field E]
    (e b t s : E) (hb : e+2*b = 0) (hne : t^2 ≠ s^2) :
    ((t*(t^2-b)-s*(s^2-b))/(t^2-s^2))^2-t^2-s^2-e-b =
      (t^2-b)*(s^2-b)/(t+s)^2 := by
  have h₂ : t+s ≠ 0 := fun h => hne (by rw [show t = -s by linear_combination h,neg_sq])
  rw [show (t*(t^2-b)-s*(s^2-b))/(t^2-s^2) = (t^2+t*s+s^2-b)/(t+s) by
    rw [div_eq_div_iff (sub_ne_zero.mpr hne) h₂]; ring]
  field_simp
  linear_combination -(t+s)^2*hb
end SelmerRank.HigherRecord
