import SelmerRank.QuarticLowDiscSolubility
import SelmerRank.GoodRamifiedNorm

/-! Lifting a residue point on a short curve and solving the two
simple-root equations in the doubling map near infinity. -/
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

theorem good_affine_lift (a b : A) (x y : k) (h : y^2=x^3+φ a*x+φ b)
    (hs : 3*x^2+φ a ≠ 0 ∨ 2*y ≠ 0) :
    ∃ X₀ Y₀ : A, φ X₀=x ∧ φ Y₀=y ∧ Y₀^2=X₀^3+a*X₀+b := by
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=A) x
  obtain ⟨w,hw⟩ := IsLocalRing.residue_surjective (R:=A) y
  rcases hs with hx|hy
  · let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ => X 0 ^ 3 + C a * X 0 + C b
    have he (i : Fin 1) : w^2 - eval (fun _ => u) (p i) ∈ localResidueIdeal v 1 := by
      rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
      simp [p,hw,hu,h]
    obtain ⟨z,hz,hf⟩ := regularPolynomial_local_lift v p (fun _ => u) (fun _ => w^2) he (by
      rw [Matrix.det_fin_one]
      simpa [p,hu] using hx)
    have hz₀ := hz 0
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at hz₀
    exact ⟨z 0,w,hz₀.trans hu,hw,by simpa [p] using (hf 0).symm⟩
  · let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ => X 0 ^ 2
    have he (i : Fin 1) : u^3 + a*u + b - eval (fun _ => w) (p i) ∈ localResidueIdeal v 1 := by
      rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
      simp [p,hw,hu,h]
    obtain ⟨z,hz,hf⟩ := regularPolynomial_local_lift v p (fun _ => w) (fun _ => u^3+a*u+b) he (by
      rw [Matrix.det_fin_one]
      simpa [p,hw] using hy)
    have hz₀ := hz 0
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at hz₀
    exact ⟨u,z 0,hu,hz₀.trans hw,by simpa [p] using hf 0⟩

theorem good_duplication_lift (d e : A) (hd : φ d = 0) (he : φ e = 0)
    (h₂ : (2:k) ≠ 0) :
    ∃ z : A, φ z = 4 ∧ (z^2-d)^2-8*e*z = 4*(z^3+d*z+e) := by
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ =>
    (X 0 ^ 2 - C d)^2 - C 8 * C e * X 0 - C 4*(X 0 ^ 3 + C d * X 0 + C e)
  have hx (i : Fin 1) : 0 - eval (fun _ => 4) (p i) ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [p,hd,he]
    ring
  obtain ⟨z,hz,hf⟩ := regularPolynomial_local_lift v p (fun _ => 4) (fun _ => 0) hx (by
    rw [Matrix.det_fin_one]
    have hn : (64:k) ≠ 0 := by rw [show (64:k) = 2^6 by ring]; exact pow_ne_zero _ h₂
    simp [p,hd,he]
    rw [map_ofNat,show (2:k)*(4^2*(2*4))-4*(3*4^2)=64 by ring]
    exact hn)
  have hz₀ := hz 0
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero,map_ofNat] at hz₀
  exact ⟨z 0,hz₀,sub_eq_zero.mp (by simpa [p] using hf 0)⟩

theorem good_duplication_square (d e z : A) (hd : φ d = 0) (he : φ e = 0)
    (hz : φ z = 4) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    ∃ t : LocalField v, t^2 * (1 + (d:LocalField v) + e) =
      (z:LocalField v)^3 + d*z + e := by
  let r := 1+d+e
  have hr : φ r = 1 := by simp [r,hd,he]
  have hu : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp (by
    rw [←IsLocalRing.residue_eq_zero_iff,hr]; exact one_ne_zero)
  let u := hu.unit
  let b := (z^3 + d*z + e) * (↑u⁻¹:A)
  have hb : φ b = 8*8 := by
    have h₀ : φ (↑u⁻¹:A) = 1 := by
      apply mul_left_cancel₀ (show φ r ≠ 0 by rw [hr]; exact one_ne_zero)
      rw [←map_mul,show r*(↑u⁻¹:A)=1 from u.mul_inv,map_one,mul_one,hr]
    simp [b,hd,he,hz,h₀]
    ring
  have h₈ : (8:k) ≠ 0 := by
    rw [show (8:k)=2^3 by ring]
    exact pow_ne_zero _ (tameResidue_two_ne_zero v hv)
  obtain ⟨t,ht⟩ := local_residue_square_lift v hv b (hb ▸ mul_ne_zero h₈ h₈) ⟨8,hb⟩
  refine ⟨t,?_⟩
  have h : b*r = z^3+d*z+e := by
    rw [show b = (z^3+d*z+e)*(↑u⁻¹:A) from rfl,mul_assoc,show (↑u⁻¹:A)*r=1 from u.inv_mul,mul_one]
  rw [ht]
  exact congrArg (A).subtype h

end SelmerRank.HigherRecord
