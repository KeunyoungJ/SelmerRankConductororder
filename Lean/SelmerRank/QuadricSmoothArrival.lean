import SelmerRank.QuadricWedgeIdentity
import SelmerRank.InvariantOrbitLift

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

theorem quadric_complement_projection (i j : Fin 20) (hij : i≠j) :
    ∃ J : Fin 18→Fin 20,(∀ l,l≠i→l≠j→∃ k,J k=l) ∧
      (∀ k,J k≠i ∧ J k≠j) := by
  let S := ((Finset.univ : Finset (Fin 20)).erase i).erase j
  have hcard : S.card=18 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  let E := (Fintype.equivFinOfCardEq (α:=S) (by rw [Fintype.card_coe,hcard])).symm
  refine ⟨fun k=>(E k).val,?_ ,?_⟩
  · intro l hi hj
    let s : S := ⟨l,Finset.mem_erase.mpr ⟨hj,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩⟩
    refine ⟨E.symm s,?_⟩
    exact congrArg Subtype.val (E.apply_symm_apply s)
  · intro k
    have h := (E k).property
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1,(Finset.mem_erase.mp h).1⟩

theorem quadricAugment_projection (T : Matrix (Fin 20) (Fin 18) k) (i j : Fin 20)
    (hij : i≠j) (J : Fin 18→Fin 20) (hcover : ∀ l,l≠i→l≠j→∃ k,J k=l)
    (hA : (quadricAugment T (quadricBasisColumns i j)).det≠0) :
    (T.submatrix J id).det≠0 := by
  intro hd
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let w : Fin 2→k := ![-(T *ᵥ v) i,-(T *ᵥ v) j]
  apply hA
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Sum.elim v w,?_ ,?_⟩
  · intro h
    apply hv
    funext l
    exact congrFun h (Sum.inl l)
  · unfold quadricAugment
    rw [fromCols_mulVec_sumElim]
    funext l
    let x := quadricAugmentIndex l
    change (T *ᵥ v) x+(quadricBasisColumns i j *ᵥ w) x=0
    have hw : (quadricBasisColumns i j *ᵥ w) x =
        (if x=i then -(T *ᵥ v) i else 0)+(if x=j then -(T *ᵥ v) j else 0) := by
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      simp only [quadricBasisColumns,show (1:Fin 2)≠0 by decide,ite_false,w]
      split_ifs <;> simp
    rw [hw]
    by_cases hi : x=i
    · rw [hi,ite_eq_left rfl,ite_eq_right hij,add_zero,add_neg_cancel]
    by_cases hj : x=j
    · rw [hj,ite_eq_right hij.symm,ite_eq_left rfl,zero_add,add_neg_cancel]
    · rw [ite_eq_right hi,ite_eq_right hj,add_zero,add_zero]
      obtain ⟨z,hz⟩ := hcover x hi hj
      rw [←hz]
      exact congrFun he z

/-- The actual level-four smooth residue point has both complementary
minors required for exact integral orbit lifting. -/
theorem quadric_smoothArrival_minor :
    ∃ N : ℕ,∀ {k : Type} [Field k] [Fintype k],
      (24:k)≠0 → (331776:k)≠0 → (191102976:k)≠0 →
      N<Fintype.card k → ∀ x : Fin 20→k,
      quadricDeltaStarData.eval x=0 → ¬quadricDeltaStarData.singular x →
      ∃ i j : Fin 20,i≠j ∧ ∃ J : Fin 18→Fin 20,
        (∀ l,l≠i→l≠j→∃ k,J k=l) ∧ (∀ k,J k≠i ∧ J k≠j) ∧
        ((quadricTangentMatrix x).submatrix J id).det≠0 ∧
        quadricDeltaStarInvariantPair.gradA x i*quadricDeltaStarInvariantPair.gradB x j-
          quadricDeltaStarInvariantPair.gradA x j*quadricDeltaStarInvariantPair.gradB x i≠0 := by
  obtain ⟨N,hN⟩ := quadric_wedge_identity
  refine ⟨N,?_⟩
  intro k _ _ hu hA hB hq x hz hs
  have h₂ : (2:k)≠0 := fun h=>hu (by rw [show (24:k)=12*2 by ring,h,mul_zero])
  have h₃ : (3:k)≠0 := fun h=>hu (by rw [show (24:k)=8*3 by ring,h,mul_zero])
  have h₄ : (4:k)≠0 := fun h=>hu (by rw [show (24:k)=6*4 by ring,h,mul_zero])
  obtain ⟨i,j,hij⟩ := quadricDeltaStarInvariantPair.smoothInvariant_minor 4
    (by exact_mod_cast h₄) quadricInvariantPair_homogeneous.1 quadricInvariantPair_homogeneous.2 h₂ h₃ x hz hs
  have hne : i≠j := by intro h; subst j; exact hij (sub_self _)
  obtain ⟨c,hc,he⟩ := hN hu hA hB hq
  have hp := congrArg (eval x) (he i j)
  rw [quadricAugmentedPolynomial_eval,map_mul,eval_C] at hp
  have hq₀ : eval x (quadricInvariantMinorPolynomial i j)≠0 := by
    simpa [quadricInvariantMinorPolynomial,IntegralInvariantDiscriminant.gradA,
      IntegralInvariantDiscriminant.gradB] using hij
  have haug : (quadricAugment (quadricTangentMatrix x) (quadricBasisColumns i j)).det≠0 := by
    rw [hp]
    exact mul_ne_zero hc hq₀
  obtain ⟨J,hcover,hJ⟩ := quadric_complement_projection i j hne
  exact ⟨i,j,hne,J,hcover,hJ,quadricAugment_projection _ _ _ hne J hcover haug,hij⟩

end SelmerRank
