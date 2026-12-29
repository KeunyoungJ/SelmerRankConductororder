import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerNorm

/-! A point over a ramified quadratic field with abscissa
at a prescribed square-root displacement from a split root. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (a : Fˣ) (h : ∀ z : F, z^2 ≠ a.val)
local notation "L" => QuadraticField a h
local notation "i" => algebraMap F L
local instance kramerRamifiedSecantChar : CharZero L := charZero_of_injective_algebraMap (i).injective

theorem kramer_ramified_secant (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (z : L) (hz : z ≠ 0)
    (u b : F) (hb : b ≠ 0) (ht : ∀ t : F, t^2 ≠ -u)
    (hZ : z^2 = i u) (hs : ∀ σ : L ≃ₐ[F] L, σ ≠ 1 → σ z = -z)
    (y : L) (hy : y^2 = shortRhs (W⁄L) (i r+z))
    (hm : ∃ m : F, y = z*(i m+i b*z)) :
    ∃ P : (W⁄L).toAffine.Point, ∀ Q, 2 • Q ≠ ellipticNorm W P := by
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
  obtain ⟨m,hm⟩ := hm
  have hxy : V.toAffine.Nonsingular (i r+z) y := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero V.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [shortRhs,V,WeierstrassCurve.baseChange] using hy
  let P := Affine.Point.some _ _ hxy
  refine ⟨P,?_⟩
  intro Q hQ
  have hσxy : V.toAffine.Nonsingular (σ (i r+z)) (σ y) :=
    (Affine.baseChange_nonsingular W.toAffine σ.toAlgHom.injective _ _).mpr hxy
  have hne : i r+z ≠ σ (i r+z) := by
    rw [map_add,σ.commutes,hs σ hσ]
    exact fun e => hz (by linear_combination e/2)
  have hN := congrArg (finiteExtensionPointMap («L»:=L) W) hQ
  rw [ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank a h)] at hN
  obtain ⟨_,he⟩ := shortPoint_add_formula V _ _ _ _ hxy hσxy hne
  change finiteExtensionPointMap W (2 • Q) = Affine.Point.some _ _ hxy + Affine.Point.some _ _ hσxy at hN
  rw [he] at hN
  cases h₂ : 2 • Q with
  | zero =>
    rw [h₂] at hN
    exact Affine.Point.some_ne_zero _ hN.symm
  | some x t hxt =>
    rw [h₂] at hN
    have hx : i x = ((y-σ y)/(i r+z-σ (i r+z)))^2-(i r+z)-σ (i r+z) :=
      (Affine.Point.some.inj hN).1
    have h₁ : (y-σ y)/(i r+z-σ (i r+z)) = i m := by
      rw [div_eq_iff (sub_ne_zero.mpr hne),hm,map_mul,map_add,map_mul,map_add,σ.commutes,
        σ.commutes,σ.commutes,hs σ hσ]
      ring
    have hroot : (i r)^3+V.a₄*i r+V.a₆ = 0 := by
      change (i r)^3+i W.a₄*i r+i W.a₆ = 0
      rw [←map_pow,←map_mul,←map_add,←map_add,show r^3+W.a₄*r+W.a₆=0 from hr,map_zero]
    have hline := kramer_line_secant V.a₄ V.a₆ (i r) _ _ _ _ hroot (shortPoint_equation V _ _ hxy)
      (shortPoint_equation V _ _ hσxy) hne
    dsimp only at hline
    rw [←hx,h₁,hm,map_add,σ.commutes,hs σ hσ] at hline
    have h' : i (x-r) = -(i b)^2*z^2 := by
      rw [map_sub]
      apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      linear_combination hline
    rw [hZ,←map_pow,←map_neg,←map_mul] at h'
    obtain ⟨q,hq⟩ := kramer_double_square W r hr x t hxt Q h₂
    apply ht (q/b)
    rw [div_pow,hq,(i).injective h',neg_mul,mul_comm,neg_div,mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]

end SelmerRank.HigherRecord

