import SelmerRank.DiscriminantBadIdeal
import SelmerRank.QuarticHomogeneousData
import SelmerRank.QuadricHomogeneousData

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MvPolynomial
open scoped Classical

namespace SelmerRank

/-- The cleared-denominator invariant pair with its actual polynomial
discriminant identity. -/
structure IntegralInvariantDiscriminant {n e : ℕ} (D : HomogeneousDiscriminant n e) where
  A : MvPolynomial (Fin (n+1)) ℤ
  B : MvPolynomial (Fin (n+1)) ℤ
  disc_formula : D.polynomial= -16*(4*A^3+27*B^2)

namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)
variable {R S : Type} [CommRing R] [CommRing S]

def evalA (x : Fin (n+1)→R) : R := MvPolynomial.eval x (I.A.map (Int.castRingHom R))
def evalB (x : Fin (n+1)→R) : R := MvPolynomial.eval x (I.B.map (Int.castRingHom R))

theorem evalA_map (φ : R→+*S) (x : Fin (n+1)→R) :
    φ (I.evalA x)=I.evalA (fun i=>φ (x i)) := by
  unfold evalA
  rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id,
    MvPolynomial.eval₂_eq_eval_map,MvPolynomial.map_map,
    show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

theorem evalB_map (φ : R→+*S) (x : Fin (n+1)→R) :
    φ (I.evalB x)=I.evalB (fun i=>φ (x i)) := by
  unfold evalB
  rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id,
    MvPolynomial.eval₂_eq_eval_map,MvPolynomial.map_map,
    show φ.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

theorem eval_formula (x : Fin (n+1)→R) :
    D.eval x= -16*(4*(I.evalA x)^3+27*(I.evalB x)^2) := by
  simp [HomogeneousDiscriminant.eval,HomogeneousDiscriminant.poly,I.disc_formula,evalA,evalB]

theorem singular_of_zero_invariants (x : Fin (n+1)→R) (hA : I.evalA x=0) (hB : I.evalB x=0) :
    D.singular x := by
  refine ⟨by rw [I.eval_formula,hA,hB]; ring,?_⟩
  intro i
  unfold HomogeneousDiscriminant.gradient HomogeneousDiscriminant.poly
  rw [I.disc_formula]
  simp only [map_mul,map_neg,map_ofNat,map_add,map_pow]
  simp only [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,map_neg,map_add]
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat]
  have ha := hA
  have hb := hB
  unfold evalA at ha
  unfold evalB at hb
  rw [ha,hb]
  simp

theorem invariants_nonzero_of_smooth_zero {F : Type} [Field F]
    (h₂ : (2:F)≠0) (h₃ : (3:F)≠0) (x : Fin (n+1)→F) (hz : D.eval x=0) (hs : ¬D.singular x) :
    I.evalA x≠0 ∧ I.evalB x≠0 := by
  have h16 : (-16:F)≠0 := by
    rw [neg_ne_zero,show (16:F)=2^4 by ring]
    exact pow_ne_zero _ h₂
  have h4 : (4:F)≠0 := by rw [show (4:F)=2^2 by ring]; exact pow_ne_zero _ h₂
  have h27 : (27:F)≠0 := by rw [show (27:F)=3^3 by ring]; exact pow_ne_zero _ h₃
  rw [I.eval_formula] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left h16
  constructor
  · intro hA
    rw [hA,zero_pow (by decide),mul_zero,zero_add] at hz'
    exact hs (I.singular_of_zero_invariants x hA ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp ((mul_eq_zero.mp hz').resolve_left h27)))
  · intro hB
    rw [hB,zero_pow (by decide),mul_zero,add_zero] at hz'
    exact hs (I.singular_of_zero_invariants x ((pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp ((mul_eq_zero.mp hz').resolve_left h4)) hB)

end IntegralInvariantDiscriminant

def quarticDeltaStarInvariantPair : IntegralInvariantDiscriminant quarticDeltaStarData where
  A := -27*(BinaryQuartic.ofCoeffs MvPolynomial.X).I
  B := -27*(BinaryQuartic.ofCoeffs MvPolynomial.X).J
  disc_formula := by
    change MvPolynomial.C (314928:ℤ)*(BinaryQuartic.ofCoeffs MvPolynomial.X).discInvariant=_
    rw [BinaryQuartic.discInvariant,show MvPolynomial.C (314928:ℤ)=(314928:MvPolynomial (Fin 5) ℤ) from map_ofNat _ _]
    ring

def quadricDeltaStarInvariantPair : IntegralInvariantDiscriminant quadricDeltaStarData where
  A := -27*(quadricResolventQuartic (quadricCoordinates MvPolynomial.X).1 (quadricCoordinates MvPolynomial.X).2).I
  B := -27*(quadricResolventQuartic (quadricCoordinates MvPolynomial.X).1 (quadricCoordinates MvPolynomial.X).2).J
  disc_formula := by
    change MvPolynomial.C (314928:ℤ)*
      (quadricResolventQuartic (quadricCoordinates MvPolynomial.X).1 (quadricCoordinates MvPolynomial.X).2).discInvariant=_
    rw [BinaryQuartic.discInvariant,show MvPolynomial.C (314928:ℤ)=(314928:MvPolynomial (Fin 20) ℤ) from map_ofNat _ _]
    ring

end SelmerRank
