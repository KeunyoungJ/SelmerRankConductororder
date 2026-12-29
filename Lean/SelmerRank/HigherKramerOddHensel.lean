import SelmerRank.HigherGoodHensel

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

theorem kramer_odd_residue_lift (h₂ : (2:k) ≠ 0) (a : A)
    (ha : φ a ≠ 0) (hs : IsSquare (φ a)) : ∃ z : LocalField v, z^2 = (a:LocalField v) := by
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hs
  have hn : y ≠ 0 := fun e => ha (by rw [hy,e,zero_pow (by decide)])
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective (R:=A) y
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ => X 0 ^ 2
  have he (i : Fin 1) : a - eval (fun _ => b) (p i) ∈ localResidueIdeal v 1 := by
    simp only [p,map_pow,eval_X]
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,map_pow,hb,hy,sub_self]
  obtain ⟨u,_,hu⟩ := regularPolynomial_local_lift v p (fun _ => b) (fun _ => a) he (by
    rw [Matrix.det_fin_one]
    simpa [p,hb] using mul_ne_zero h₂ hn)
  have hu' : (u 0)^2 = a := by simpa [p] using hu 0
  exact ⟨(u 0:LocalField v),by rw [←ValuationSubring.coe_subtype,←map_pow,hu']⟩

theorem kramer_odd_duplication_square (d e z : A) (hd : φ d = 0) (he : φ e = 0)
    (hz : φ z = 4) (h₂ : (2:k) ≠ 0) :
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
    exact pow_ne_zero _ h₂
  obtain ⟨t,ht⟩ := kramer_odd_residue_lift v h₂ b (hb ▸ mul_ne_zero h₈ h₈) ⟨8,hb⟩
  refine ⟨t,?_⟩
  have h : b*r = z^3+d*z+e := by
    rw [show b = (z^3+d*z+e)*(↑u⁻¹:A) from rfl,mul_assoc,show (↑u⁻¹:A)*r=1 from u.inv_mul,mul_one]
  rw [ht]
  exact congrArg (A).subtype h

end SelmerRank.HigherRecord

