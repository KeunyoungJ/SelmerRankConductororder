import SelmerRank.TernaryCubicInvariantCoordinates
import SelmerRank.HomogeneousComponentLine

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem ternaryCubic_c4_map (φ : R→+*S) (a : Fin 10→R) :
    φ (ternaryCubic_c4 a)=ternaryCubic_c4 (fun i=>φ (a i)) := by
  simp only [ternaryCubic_c4,map_add,map_mul,map_pow,map_neg,map_ofNat,map_one]

theorem ternaryCubic_c6_map (φ : R→+*S) (a : Fin 10→R) :
    φ (ternaryCubic_c6 a)=ternaryCubic_c6 (fun i=>φ (a i)) := by
  simp only [ternaryCubic_c6,map_add,map_mul,map_pow,map_neg,map_ofNat,map_one]

theorem ternaryCubic_c4_scale (a : Fin 10→R) (t : R) :
    ternaryCubic_c4 (fun i=>t*a i)=t^4*ternaryCubic_c4 a := by
  unfold ternaryCubic_c4
  ring

theorem ternaryCubic_c6_scale (a : Fin 10→R) (t : R) :
    ternaryCubic_c6 (fun i=>t*a i)=t^6*ternaryCubic_c6 a := by
  unfold ternaryCubic_c6
  ring

local notation "P" => MvPolynomial (Fin 10) ℤ

theorem ternaryCubic_c4_homogeneous : (ternaryCubic_c4 MvPolynomial.X : P).IsHomogeneous 4 := by
  apply homogeneous_of_full_line_top
  let ψ : P→+*P[X] := (mvPolynomialAffineLine MvPolynomial.X 0).comp
    (MvPolynomial.map MvPolynomial.C)
  have hX (i : Fin 10) : ψ (MvPolynomial.X i)=X*C (MvPolynomial.X i) := by
    simp [ψ,mvPolynomialAffineLine]
  change (ψ (ternaryCubic_c4 MvPolynomial.X)).coeff 4=ternaryCubic_c4 MvPolynomial.X
  rw [ternaryCubic_c4_map, show (fun i=>ψ (MvPolynomial.X i))=
    (fun i=>X*C (MvPolynomial.X i)) from funext hX,ternaryCubic_c4_scale,
    ←ternaryCubic_c4_map C, mul_comm,coeff_C_mul_X_pow]
  simp

theorem ternaryCubic_c6_homogeneous : (ternaryCubic_c6 MvPolynomial.X : P).IsHomogeneous 6 := by
  apply homogeneous_of_full_line_top
  let ψ : P→+*P[X] := (mvPolynomialAffineLine MvPolynomial.X 0).comp
    (MvPolynomial.map MvPolynomial.C)
  have hX (i : Fin 10) : ψ (MvPolynomial.X i)=X*C (MvPolynomial.X i) := by
    simp [ψ,mvPolynomialAffineLine]
  change (ψ (ternaryCubic_c6 MvPolynomial.X)).coeff 6=ternaryCubic_c6 MvPolynomial.X
  rw [ternaryCubic_c6_map, show (fun i=>ψ (MvPolynomial.X i))=
    (fun i=>X*C (MvPolynomial.X i)) from funext hX,ternaryCubic_c6_scale,
    ←ternaryCubic_c6_map C,mul_comm,coeff_C_mul_X_pow]
  simp

theorem ternaryCubicAStar_homogeneous : ternaryCubicAStar.IsHomogeneous 4 := by
  rw [ternaryCubicAStar,show (-27:P)=MvPolynomial.C (-27:ℤ) by norm_num]
  exact ternaryCubic_c4_homogeneous.C_mul _

theorem ternaryCubicBStar_homogeneous : ternaryCubicBStar.IsHomogeneous 6 := by
  rw [ternaryCubicBStar,show (-54:P)=MvPolynomial.C (-54:ℤ) by norm_num]
  exact ternaryCubic_c6_homogeneous.C_mul _

end SelmerRank
