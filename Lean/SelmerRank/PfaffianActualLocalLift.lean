import SelmerRank.PfaffianSmoothArrival
import SelmerRank.TameResidueField

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField Matrix MvPolynomial
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Exact lifting at an arbitrary smooth level-five residue arrival,
for the actual invariant pair and the actual integral SL chart. -/
theorem pfaffian_actualLocal_lift (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ N : ℕ,∀ (v : FinitePrime K),
      (30:LocalResidue v)≠0 → (1296:LocalResidue v)≠0 → (46656:LocalResidue v)≠0 →
      N<Nat.card (LocalResidue v) →
      ∀ (a z : Fin 50→LocalIntegers v),
      (∀ i,IsLocalRing.residue (LocalIntegers v) (a i)=IsLocalRing.residue (LocalIntegers v) (z i)) →
      (pfaffianActualInvariantPair hD N₀).evalA a=(pfaffianActualInvariantPair hD N₀).evalA z →
      (pfaffianActualInvariantPair hD N₀).evalB a=(pfaffianActualInvariantPair hD N₀).evalB z →
      (pfaffianScaledDiscriminantData hD).eval (IsLocalRing.residue (LocalIntegers v) ∘ z)=0 →
      ¬(pfaffianScaledDiscriminantData hD).singular (IsLocalRing.residue (LocalIntegers v) ∘ z) →
      ∃ t : Fin 48→LocalIntegers v,(∀ i,t i∈localResidueIdeal v 1) ∧
        ∀ i,eval t (pfaffianSLChart a i)=z i := by
  obtain ⟨N,hN⟩ := pfaffian_smoothArrival_minor hInv hD N₀
  refine ⟨N,?_⟩
  intro v hu hA hB hq a z hres ha hb hz hs
  let φ := IsLocalRing.residue (LocalIntegers v)
  let x := φ ∘ z
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hq
  obtain ⟨i,j,hij,J,hcover,hJ,hjac,hminor⟩ := hN hu hA hB hq x hz hs
  have hx : (fun l=>φ (a l))=x := funext hres
  let I := (pfaffianActualInvariantPair hD N₀)
  let A := I.A.map (Int.castRingHom (LocalIntegers v))
  let B := I.B.map (Int.castRingHom (LocalIntegers v))
  have hmapA : A.map φ=I.A.map (Int.castRingHom (LocalResidue v)) := by
    dsimp [A]
    rw [MvPolynomial.map_map,show φ.comp (Int.castRingHom (LocalIntegers v))=
      Int.castRingHom (LocalResidue v) from Subsingleton.elim _ _]
  have hmapB : B.map φ=I.B.map (Int.castRingHom (LocalResidue v)) := by
    dsimp [B]
    rw [MvPolynomial.map_map,show φ.comp (Int.castRingHom (LocalIntegers v))=
      Int.castRingHom (LocalResidue v) from Subsingleton.elim _ _]
  have hzero : φ ∘ (0:Fin 48→LocalIntegers v)=(0:Fin 48→LocalResidue v) :=
    funext fun i=>map_zero φ
  have hres' (l : Fin 50) : z l-eval 0 (pfaffianSLChart a l)∈localResidueIdeal v 1 := by
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero]
    change φ (z l)=φ (eval 0 (pfaffianSLChart a l))
    rw [MvPolynomial.map_eval,hzero,pfaffianSLChart_coeff_map,hx,pfaffianSLChart_zero_eval]
    rfl
  refine invariantOrbit_local_lift v (pfaffianSLChart a) A B z J i j hij hcover hres' ?_ ?_ ?_ ?_
  · intro t
    change I.evalA (fun l=>eval t (pfaffianSLChart a l))=I.evalA z
    exact (pfaffianSLChart_invariant hInv hD N₀ a t).1.trans ha
  · intro t
    change I.evalB (fun l=>eval t (pfaffianSLChart a l))=I.evalB z
    exact (pfaffianSLChart_invariant hInv hD N₀ a t).2.trans hb
  · change (Matrix.of fun i j=>eval (φ ∘ (0:Fin 48→LocalIntegers v))
      (pderiv j (map φ (pfaffianSLChart a (J i))))).det≠0
    simp_rw [hzero,pfaffianSLChart_coeff_map,hx]
    exact hjac
  · change eval x (pderiv i (A.map φ))*eval x (pderiv j (B.map φ))-
      eval x (pderiv j (A.map φ))*eval x (pderiv i (B.map φ))≠0
    rw [hmapA,hmapB]
    exact hminor

end SelmerRank
