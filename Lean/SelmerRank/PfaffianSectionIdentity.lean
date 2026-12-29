import SelmerRank.PfaffianInvariantTangent
import SelmerRank.SectionPolynomialIdentity

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial
open scoped Classical

namespace SelmerRank

/-- Distinct invariant sections give disjoint chart images, so a
bounded-degree polynomial identity on all section charts extends
over the entire pfaffian representation for sufficiently large fields. -/
theorem pfaffianSection_identity (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (d : ℕ) :
    ∃ N : ℕ, ∀ {k : Type} [Field k] [Fintype k],
      (30:k)≠0 → (1296:k)≠0 → (46656:k)≠0 →
      N < Fintype.card k →
      ∀ P : MvPolynomial (Fin 50) k, P.totalDegree≤d →
        (∀ A B : k,∀ t : Fin 48→k,
          eval (fun i=>eval t (pfaffianSLChart (SectionKernel.pfaffianSection A B) i)) P=0) →
        P=0 := by
  obtain ⟨M,D,h⟩ := pfaffianSLChart_section_image_bound
  refine ⟨max (2*D) (2*M*d),?_⟩
  intro k _ _ hu hA hB hq P hd hp
  obtain ⟨hq₁,hq₂⟩ := max_lt_iff.mp hq
  let f (z : k×k) (t : Fin 48→k) := fun i : Fin 50=>
    eval t (pfaffianSLChart (SectionKernel.pfaffianSection z.1 z.2) i)
  let I (x : Fin 50→k) :=
    ((pfaffianActualInvariantPair hD N₀).evalA x/1296,(pfaffianActualInvariantPair hD N₀).evalB x/46656)
  have hI (z : k×k) (t : Fin 48→k) : I (f z t)=z := by
    have he := pfaffianSLChart_invariant hInv hD N₀ (SectionKernel.pfaffianSection z.1 z.2) t
    have hv := pfaffianActualInvariantPair_section hD N₀ z.1 z.2
    apply Prod.ext
    · change (pfaffianActualInvariantPair hD N₀).evalA (f z t)/1296=z.1
      rw [he.1,hv.1,mul_comm,mul_div_cancel_right₀ _ hA]
    · change (pfaffianActualInvariantPair hD N₀).evalB (f z t)/46656=z.2
      rw [he.2,hv.2,mul_comm,mul_div_cancel_right₀ _ hB]
  let U := Finset.univ.biUnion (fun z=>Finset.univ.image (f z))
  have hU : Fintype.card k^50≤2*M*U.card :=
    SectionTest.packing f I hI (2*M) (fun z=>h z.1 z.2 hu hq₁)
  apply SectionTest.identity_of_card U P (2*M) hU
    (lt_of_le_of_lt (Nat.mul_le_mul_left (2*M) hd) hq₂)
  intro x hx
  obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz
  exact hp z.1 z.2 t

end SelmerRank
