import SelmerRank.InvariantFiberCount
import SelmerRank.QuadricDiscriminantDegreeTop

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Polynomial Matrix
open scoped Classical

namespace SelmerRank

/-- For the actual two-quadric invariant pair the degrees are 8 and 12.
Use the top coefficient of the resolvent on a line through the origin,
without expanding the discriminant in twenty variables. -/
theorem quadricInvariantPair_homogeneous :
    quadricDeltaStarInvariantPair.A.IsHomogeneous 8 ∧
      quadricDeltaStarInvariantPair.B.IsHomogeneous 12 := by
  let R := MvPolynomial (Fin 20) ℤ
  let a : Fin 20→R := MvPolynomial.X
  let y : Fin 20→R[X] := fun i=>C (a i)*X+C 0
  let ψ : R→+*R[X] := (mvPolynomialAffineLine a 0).comp (MvPolynomial.map MvPolynomial.C)
  have hψ (i : Fin 20) : ψ (a i)=y i := by
    change mvPolynomialAffineLine a 0 (MvPolynomial.map (MvPolynomial.C : ℤ→+*R) (MvPolynomial.X i))=y i
    rw [MvPolynomial.map_X]
    simp [mvPolynomialAffineLine,y]
  let f := quadricResolventQuartic (quadricCoordinates a).1 (quadricCoordinates a).2
  let g := quadricResolventQuartic (quadricCoordinates y).1 (quadricCoordinates y).2
  have hfg : f.map ψ=g := by
    unfold f
    rw [quadricResolventQuartic_map]
    have hc := quadricCoordinates_map a ψ
    rw [show (fun i=>ψ (a i))=y from funext hψ] at hc
    have h₁ : (quadricCoordinates y).1=(quadricCoordinates a).1.map ψ := congrArg Prod.fst hc
    have h₂ : (quadricCoordinates y).2=(quadricCoordinates a).2.map ψ := congrArg Prod.snd hc
    rw [←h₁,←h₂]
  have htop : QuarticDegreeTop 4 g f := by
    apply quadricResolvent_degreeTop
    · intro i j
      fin_cases i <;> fin_cases j <;> exact PolynomialDegreeTop.linear _ _
    · intro i j
      fin_cases i <;> fin_cases j <;> exact PolynomialDegreeTop.linear _ _
  have hI : ψ f.I=g.I := by
    rw [←hfg]
    simp only [BinaryQuartic.I,BinaryQuartic.map,map_mul,map_sub,map_pow,map_add,map_ofNat]
  have hJ : ψ f.J=g.J := by
    rw [←hfg]
    simp only [BinaryQuartic.J,BinaryQuartic.map,map_mul,map_sub,map_pow,map_add,map_ofNat]
  constructor
  · apply homogeneous_of_full_line_top
    change Polynomial.coeff (ψ (-27*f.I)) 8=-27*f.I
    have hm : ψ (-27*f.I)=Polynomial.C (-27:R)*g.I := by
      rw [map_mul,hI,map_neg,map_ofNat,map_neg,map_ofNat]
    exact (congrArg (fun p : R[X]=>p.coeff 8) hm).trans (htop.invariantI.C_mul (-27:R)).2
  · apply homogeneous_of_full_line_top
    change Polynomial.coeff (ψ (-27*f.J)) 12=-27*f.J
    have hm : ψ (-27*f.J)=Polynomial.C (-27:R)*g.J := by
      rw [map_mul,hJ,map_neg,map_ofNat,map_neg,map_ofNat]
    exact (congrArg (fun p : R[X]=>p.coeff 12) hm).trans (htop.invariantJ.C_mul (-27:R)).2

theorem quadric_smoothInvariantFiber_count :
    ∃ M : ℕ, ∀ {k : Type} [Field k] [Fintype k]
      (_h₂ : (2:k)≠0) (_h₃ : (3:k)≠0) (a b : k) (S : Finset (Fin 20→k)),
      (∀ x∈S,quadricDeltaStarInvariantPair.evalA x=a ∧ quadricDeltaStarInvariantPair.evalB x=b) →
      (∀ x∈S,quadricDeltaStarData.eval x=0 ∧ ¬quadricDeltaStarData.singular x) →
      S.card≤M*(Fintype.card k)^18 := by
  obtain ⟨M,hM⟩ := quadricDeltaStarInvariantPair.smoothInvariantFiber_count 4
    quadricInvariantPair_homogeneous.1 quadricInvariantPair_homogeneous.2
  refine ⟨M,fun {k} _ _ h₂ h₃ a b S hS hreg=>?_⟩
  exact hM (show (4:k)≠0 by rw [show (4:k)=(2:k)^2 by ring]; exact pow_ne_zero _ h₂)
    h₂ h₃ a b S hS hreg

end SelmerRank
