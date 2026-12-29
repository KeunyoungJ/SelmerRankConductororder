import SelmerRank.PfaffianPairLine

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem pfaffianMatrixCharacter_map (φ : R→+*S) (g h : Matrix (Fin 5) (Fin 5) R) :
    φ (pfaffianMatrixCharacter g h)=pfaffianMatrixCharacter (g.map φ) (h.map φ) := by
  unfold pfaffianMatrixCharacter
  rw [map_mul,map_pow,φ.map_det,φ.map_det]
  rfl

theorem pfaffianActionVector_map (φ : R→+*S) (g h : Matrix (Fin 5) (Fin 5) R) (a : Fin 50→R) :
    (fun i=>φ ((pfaffianActionMatrix g h *ᵥ a) i))=
      pfaffianActionMatrix (g.map φ) (h.map φ) *ᵥ (fun i=>φ (a i)) := by
  funext i
  rw [φ.map_mulVec,pfaffianActionMatrix_map]
  rfl

/-- The two Fisher polynomial witnesses individually transform with
characters four and six, over every coefficient ring. -/
theorem pfaffianPair_relative (hInv : FisherPfaffianRelativeInvariantInput)
    (hDisc : FisherPfaffianDiscriminantInput)
    (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ) (hs : s=1∨s= -1)
    (hrel : c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial)
    (a : Fin 50→R) (g h : Matrix (Fin 5) (Fin 5) R) :
    let b := pfaffianActionMatrix g h *ᵥ a
    let χ := pfaffianMatrixCharacter g h
    pfaffianInvariantEval c4 b=χ^4*pfaffianInvariantEval c4 a ∧
      pfaffianInvariantEval c6 b=χ^6*pfaffianInvariantEval c6 a := by
  let I := Fin 50 ⊕ ((Fin 5×Fin 5) ⊕ (Fin 5×Fin 5))
  let U := MvPolynomial I ℤ
  let L := FractionRing U
  let x : Fin 50→U := fun i=>X (Sum.inl i)
  let G : Matrix (Fin 5) (Fin 5) U := fun i j=>X (Sum.inr (Sum.inl (i,j)))
  let H : Matrix (Fin 5) (Fin 5) U := fun i j=>X (Sum.inr (Sum.inr (i,j)))
  let y := pfaffianActionMatrix G H *ᵥ x
  let χ := pfaffianMatrixCharacter G H
  let φ : U→+*L := algebraMap U L
  have hD : pfaffianDiscriminant x≠0 := by
    have hp : pfaffianDiscriminantPolynomial≠0 := by
      intro hz
      exact hDisc.ne_zero (by rw [hz,map_zero])
    let ρ : MvPolynomial (Fin 50) ℤ→+*U := (rename Sum.inl).toRingHom
    have hx : (fun i=>ρ (X i))=x := funext fun i=>rename_X _ _
    have he : ρ pfaffianDiscriminantPolynomial=pfaffianDiscriminant x :=
      (pfaffianDiscriminant_map MvPolynomial.X ρ).trans (congrArg pfaffianDiscriminant hx)
    rw [←he]
    intro hz
    exact hp ((rename_injective _ Sum.inl_injective) (hz.trans (map_zero ρ).symm))
  have hD' : pfaffianDiscriminant (fun i=>φ (x i))≠0 := by
    rw [←pfaffianDiscriminant_map]
    exact fun hz=>hD ((IsFractionRing.injective U L) (hz.trans (map_zero φ).symm))
  have he := pfaffianPair_relative_nonsingular hInv c4 c6 s hs hrel (fun i=>φ (x i)) (G.map φ) (H.map φ) hD'
  change pfaffianInvariantEval c4 (pfaffianActionMatrix (G.map φ) (H.map φ) *ᵥ (fun i=>φ (x i)))=
    pfaffianMatrixCharacter (G.map φ) (H.map φ)^4*pfaffianInvariantEval c4 (fun i=>φ (x i)) ∧
    pfaffianInvariantEval c6 (pfaffianActionMatrix (G.map φ) (H.map φ) *ᵥ (fun i=>φ (x i)))=
    pfaffianMatrixCharacter (G.map φ) (H.map φ)^6*pfaffianInvariantEval c6 (fun i=>φ (x i)) at he
  have hy : (fun i=>φ (y i))=pfaffianActionMatrix (G.map φ) (H.map φ) *ᵥ (fun i=>φ (x i)) :=
    pfaffianActionVector_map φ G H x
  have hχ : φ χ=pfaffianMatrixCharacter (G.map φ) (H.map φ) := pfaffianMatrixCharacter_map φ G H
  have hA : pfaffianInvariantEval c4 y=χ^4*pfaffianInvariantEval c4 x := by
    apply IsFractionRing.injective U L
    rw [pfaffianInvariantEval_map,map_mul,map_pow,pfaffianInvariantEval_map,hy,hχ]
    exact he.1
  have hB : pfaffianInvariantEval c6 y=χ^6*pfaffianInvariantEval c6 x := by
    apply IsFractionRing.injective U L
    rw [pfaffianInvariantEval_map,map_mul,map_pow,pfaffianInvariantEval_map,hy,hχ]
    exact he.2
  let ψ : U→+*R := MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim a
    (Sum.elim (fun ij : Fin 5×Fin 5=>g ij.1 ij.2) (fun ij : Fin 5×Fin 5=>h ij.1 ij.2)))
  have hψx : (fun i=>ψ (x i))=a := funext fun i=>MvPolynomial.eval₂Hom_X' _ _ _
  have hψG : G.map ψ=g := Matrix.ext fun i j=>MvPolynomial.eval₂Hom_X' _ _ _
  have hψH : H.map ψ=h := Matrix.ext fun i j=>MvPolynomial.eval₂Hom_X' _ _ _
  have hψy : (fun i=>ψ (y i))=pfaffianActionMatrix g h *ᵥ a := by
    rw [show (fun i=>ψ (y i))=_ from pfaffianActionVector_map ψ G H x,hψG,hψH,hψx]
  have hψχ : ψ χ=pfaffianMatrixCharacter g h := by
    rw [show ψ χ=_ from pfaffianMatrixCharacter_map ψ G H,hψG,hψH]
  have hA' := congrArg ψ hA
  have hB' := congrArg ψ hB
  rw [pfaffianInvariantEval_map,map_mul,map_pow,pfaffianInvariantEval_map,hψy,hψx,hψχ] at hA' hB'
  exact ⟨hA',hB'⟩

end SelmerRank
