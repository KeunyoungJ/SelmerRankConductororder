import SelmerRank.HigherKramerOddHensel

/-! A residue square root of a unit lifts at every odd residue
characteristic, including three. -/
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

theorem kramer_general_duplication_lift (j d e : A) (hj : φ j = 0) (hd : φ d = 0) (he : φ e = 0)
    (h₂ : (2:k) ≠ 0) :
    ∃ z : A, φ z = 4 ∧ (z^2-d)^2-4*e*(2*z+j) = 4*(z^3+j*z^2+d*z+e) := by
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ =>
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.C d)^2 - MvPolynomial.C 4 * MvPolynomial.C e * (MvPolynomial.C 2*MvPolynomial.X 0+MvPolynomial.C j) - MvPolynomial.C 4*(MvPolynomial.X 0 ^ 3 + MvPolynomial.C j * MvPolynomial.X 0 ^ 2 + MvPolynomial.C d * MvPolynomial.X 0 + MvPolynomial.C e)
  have hx (i : Fin 1) : 0 - eval (fun _ => 4) (p i) ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [p,hj,hd,he]
    ring
  obtain ⟨z,hz,hf⟩ := regularPolynomial_local_lift v p (fun _ => 4) (fun _ => 0) hx (by
    rw [Matrix.det_fin_one]
    have hn : (64:k) ≠ 0 := by rw [show (64:k) = 2^6 by ring]; exact pow_ne_zero _ h₂
    simp [p,hj,hd,he]
    rw [map_ofNat,show (2:k)*(4^2*(2*4))-4*(3*4^2)=64 by ring]
    exact hn)
  have hz₀ := hz 0
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero,map_ofNat] at hz₀
  exact ⟨z 0,hz₀,sub_eq_zero.mp (by simpa [p] using hf 0)⟩

theorem kramer_general_duplication_square (j d e z : A) (hj : φ j = 0) (hd : φ d = 0) (he : φ e = 0)
    (hz : φ z = 4) (h₂ : (2:k) ≠ 0) :
    ∃ t : LocalField v, t^2 * (1 + (j:LocalField v) + d + e) =
      (z:LocalField v)^3 + j*z^2 + d*z + e := by
  let r := 1+j+d+e
  have hr : φ r = 1 := by simp [r,hj,hd,he]
  have hu : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp (by
    rw [←IsLocalRing.residue_eq_zero_iff,hr]; exact one_ne_zero)
  let u := hu.unit
  let b := (z^3 + j*z^2 + d*z + e) * (↑u⁻¹:A)
  have hb : φ b = 8*8 := by
    have h₀ : φ (↑u⁻¹:A) = 1 := by
      apply mul_left_cancel₀ (show φ r ≠ 0 by rw [hr]; exact one_ne_zero)
      rw [←map_mul,show r*(↑u⁻¹:A)=1 from u.mul_inv,map_one,mul_one,hr]
    simp [b,hj,hd,he,hz,h₀]
    ring
  have h₈ : (8:k) ≠ 0 := by
    rw [show (8:k)=2^3 by ring]
    exact pow_ne_zero _ h₂
  obtain ⟨t,ht⟩ := kramer_odd_residue_lift v h₂ b (hb ▸ mul_ne_zero h₈ h₈) ⟨8,hb⟩
  refine ⟨t,?_⟩
  have h : b*r = z^3+j*z^2+d*z+e := by
    rw [show b = (z^3+j*z^2+d*z+e)*(↑u⁻¹:A) from rfl,mul_assoc,show (↑u⁻¹:A)*r=1 from u.inv_mul,mul_one]
  rw [ht]
  exact congrArg (A).subtype h

end SelmerRank.HigherRecord


