import SelmerRank.HomogeneousLineWitness

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {n e : ℕ} {R S : Type} [CommRing R] [CommRing S]

def genericDiscriminantLine (u : Fin n→R) (P : MvPolynomial (Fin (n+1)) R) :
    (MvPolynomial (Fin n) R)[X] :=
  MvPolynomial.finSuccEquiv R n (mvPolynomialShear u P)

theorem genericDiscriminantLine_specialize (u : Fin n→R) (P : MvPolynomial (Fin (n+1)) R)
    (φ : R→+*S) (y : Fin n→S) :
    (genericDiscriminantLine u P).map (MvPolynomial.eval₂Hom φ y)=
      mvPolynomialAffineLine (Fin.cons 1 (fun i=>φ (u i))) (Fin.cons 0 y) (MvPolynomial.map φ P) := by
  unfold genericDiscriminantLine
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialShear,mvPolynomialAffineLine,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,Polynomial.map_mul,hp,MvPolynomial.map_X]
    congr 1
    cases i using Fin.cases with
    | zero => simp [mvPolynomialShear,mvPolynomialAffineLine,MvPolynomial.finSuccEquiv_X_zero]
    | succ i => simp [mvPolynomialShear,mvPolynomialAffineLine,MvPolynomial.finSuccEquiv_apply,add_comm]

theorem genericDiscriminantLine_map (u : Fin n→R) (P : MvPolynomial (Fin (n+1)) R)
    (φ : R→+*S) :
    (genericDiscriminantLine u P).map (MvPolynomial.map φ)=genericDiscriminantLine (fun i=>φ (u i)) (MvPolynomial.map φ P) := by
  unfold genericDiscriminantLine
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialShear,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,Polynomial.map_mul,hp,MvPolynomial.map_X]
    congr 1
    cases i using Fin.cases with
    | zero => simp [mvPolynomialShear,MvPolynomial.finSuccEquiv_X_zero]
    | succ i => simp [mvPolynomialShear,MvPolynomial.finSuccEquiv_apply]

theorem genericDiscriminantLine_top (u : Fin n→R) {P : MvPolynomial (Fin (n+1)) R}
    (h : P.IsHomogeneous e) :
    PolynomialDegreeTop e (genericDiscriminantLine u P)
      (MvPolynomial.C (MvPolynomial.eval (Fin.cons 1 u) P)) := by
  rw [genericDiscriminantLine,mvPolynomialShear_finSuccEquiv]
  have hh := mvPolynomialAffineLine_top (h.map (MvPolynomial.C : R→+*MvPolynomial (Fin n) R))
    (Fin.cons 1 (fun i=>MvPolynomial.C (u i))) (Fin.cons 0 MvPolynomial.X)
  convert hh using 1
  rw [MvPolynomial.eval_map]
  rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem genericDiscriminantLine_irreducible {F : Type} [Field F] (u : Fin n→F)
    {P : MvPolynomial (Fin (n+1)) F} (h : Irreducible P) :
    Irreducible (genericDiscriminantLine u P) := by
  let E := (mvPolynomialShearEquiv u).trans (MvPolynomial.finSuccEquiv F n)
  change Irreducible (E P)
  rw [MulEquiv.irreducible_iff]
  exact h

def genericDiscriminantResultant (u : Fin n→R) (P : MvPolynomial (Fin (n+1)) R) (e : ℕ) :
    MvPolynomial (Fin n) R :=
  let p := genericDiscriminantLine u P
  (polynomialSylvester e (e-1) p p.derivative).det

theorem genericDiscriminantResultant_specialize (u : Fin n→R) (P : MvPolynomial (Fin (n+1)) R) (e : ℕ)
    (φ : R→+*S) (y : Fin n→S) :
    MvPolynomial.eval₂ φ y (genericDiscriminantResultant u P e)=
      let p := mvPolynomialAffineLine (Fin.cons 1 (fun i=>φ (u i))) (Fin.cons 0 y) (MvPolynomial.map φ P)
      (polynomialSylvester e (e-1) p p.derivative).det := by
  let ψ := MvPolynomial.eval₂Hom φ y
  unfold genericDiscriminantResultant
  change ψ _=_
  rw [ψ.map_det]
  change ((polynomialSylvester e (e-1) (genericDiscriminantLine u P)
    (genericDiscriminantLine u P).derivative).map ψ).det=_
  rw [polynomialSylvester_map,← Polynomial.derivative_map,genericDiscriminantLine_specialize]

theorem genericDiscriminantResultant_map (u : Fin n→R) (P : MvPolynomial (Fin (n+1)) R) (e : ℕ)
    (φ : R→+*S) :
    MvPolynomial.map φ (genericDiscriminantResultant u P e)=
      genericDiscriminantResultant (fun i=>φ (u i)) (MvPolynomial.map φ P) e := by
  unfold genericDiscriminantResultant
  rw [(MvPolynomial.map φ).map_det]
  change ((polynomialSylvester e (e-1) (genericDiscriminantLine u P)
    (genericDiscriminantLine u P).derivative).map (MvPolynomial.map φ)).det=_
  rw [polynomialSylvester_map,← Polynomial.derivative_map,genericDiscriminantLine_map]

end SelmerRank
