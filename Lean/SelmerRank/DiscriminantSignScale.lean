import SelmerRank.HigherInvariantPairs

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Polynomial Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

theorem scale_resultant (c : ℤ) (hc : c≠0) :
    (D.scale c hc).resultant=c^(e-1+e)*D.resultant := by
  unfold resultant scale
  dsimp only
  rw [map_mul,show mvPolynomialAffineLine D.direction (Fin.cons 0 D.base) (MvPolynomial.C c)=C c by
    simp [mvPolynomialAffineLine],derivative_mul,derivative_C,zero_mul,zero_add,polynomialSylvester_C_mul,Matrix.det_smul]
  rw [Fintype.card_fin]

theorem scale_gradient {R : Type} [CommRing R] (c : ℤ) (hc : c≠0)
    (i : Fin (n+1)) (x : Fin (n+1)→R) : (D.scale c hc).gradient i x=(c:R)*D.gradient i x := by
  unfold gradient poly scale
  rw [map_mul,MvPolynomial.map_C,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add,
    map_mul,MvPolynomial.eval_C]
  rfl

theorem signScale_singular {R : Type} [CommRing R] (s : ℤ) (hs : s=1∨s= -1)
    (x : Fin (n+1)→R) : (D.scale s (invariantSign_ne_zero hs)).singular x↔D.singular x := by
  unfold singular
  rw [scale_eval]
  simp_rw [scale_gradient]
  rcases hs with rfl|rfl <;> simp

variable {K : Type} [Field K] [NumberField K]

theorem signScale_exceptionalPlaces (s : ℤ) (hs : s=1∨s= -1) :
    (D.scale s (invariantSign_ne_zero hs)).exceptionalPlaces K=D.exceptionalPlaces K := by
  ext v
  rw [← not_iff_not,exceptionalPlaces_iff,exceptionalPlaces_iff,scale_leading,scale_resultant]
  rcases hs with rfl|rfl <;> simp

theorem signScale_badOrder (s : ℤ) (hs : s=1∨s= -1) (x : Fin (n+1)→𝓞 K) (v : FinitePrime K) :
    (D.scale s (invariantSign_ne_zero hs)).badOrder x v=D.badOrder x v := by
  unfold badOrder
  rw [signScale_exceptionalPlaces _ _ hs,signScale_singular _ _ hs,scale_eval]
  rcases hs with rfl|rfl <;> simp [coeffOrder_neg]

theorem signScale_badIdeal (s : ℤ) (hs : s=1∨s= -1) (x : Fin (n+1)→𝓞 K) :
    (D.scale s (invariantSign_ne_zero hs)).badIdeal x=D.badIdeal x := by
  apply Subtype.ext
  change idealOfOrders ((D.scale s (invariantSign_ne_zero hs)).badOrder x)=idealOfOrders (D.badOrder x)
  rw [show (D.scale s (invariantSign_ne_zero hs)).badOrder x=D.badOrder x from funext (D.signScale_badOrder s hs x)]

theorem signScale_squareDiscOrder (s : ℤ) (hs : s=1∨s= -1) (x : Fin (n+1)→𝓞 K) (v : FinitePrime K) :
    (D.scale s (invariantSign_ne_zero hs)).squareDiscOrder x v=D.squareDiscOrder x v := by
  unfold squareDiscOrder
  rw [signScale_exceptionalPlaces _ _ hs,scale_eval]
  rcases hs with rfl|rfl <;> simp [coeffOrder_neg]

theorem signScale_squareDiscIdeal (s : ℤ) (hs : s=1∨s= -1) (x : Fin (n+1)→𝓞 K) :
    (D.scale s (invariantSign_ne_zero hs)).squareDiscIdeal x=D.squareDiscIdeal x := by
  unfold squareDiscIdeal
  rw [show (D.scale s (invariantSign_ne_zero hs)).squareDiscOrder x=D.squareDiscOrder x from
    funext (D.signScale_squareDiscOrder s hs x)]

end SelmerRank.HomogeneousDiscriminant
