import SelmerRank.CubicWedgeIdentity
import SelmerRank.InvariantOrbitLift

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {k : Type} [Field k]

theorem cubic_complement_projection (i j : Fin 10) (hij : i≠j) :
    ∃ J : Fin 8→Fin 10,(∀ l,l≠i→l≠j→∃ k,J k=l) ∧
      (∀ k,J k≠i ∧ J k≠j) := by
  let S := ((Finset.univ : Finset (Fin 10)).erase i).erase j
  have hcard : S.card=8 := by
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

theorem cubicAugment_projection (T : Matrix (Fin 10) (Fin 8) k) (i j : Fin 10)
    (hij : i≠j) (J : Fin 8→Fin 10) (hcover : ∀ l,l≠i→l≠j→∃ k,J k=l)
    (hA : (cubicAugment T (cubicBasisColumns i j)).det≠0) :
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
  · unfold cubicAugment
    rw [fromCols_mulVec_sumElim]
    funext l
    let x := cubicAugmentIndex l
    change (T *ᵥ v) x+(cubicBasisColumns i j *ᵥ w) x=0
    have hw : (cubicBasisColumns i j *ᵥ w) x =
        (if x=i then -(T *ᵥ v) i else 0)+(if x=j then -(T *ᵥ v) j else 0) := by
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      simp only [cubicBasisColumns,show (1:Fin 2)≠0 by decide,ite_false,w]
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

variable {K : Type} [Field K] [NumberField K]

/-- The actual level-three smooth residue point has both complementary
minors required for exact integral orbit lifting. -/
theorem cubic_smoothArrival_minor (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀) :
    ∃ N : ℕ,∀ {k : Type} [Field k] [Fintype k],
      (2:k)≠0 → (3:k)≠0 → (1296:k)≠0 → (46656:k)≠0 →
      N<Fintype.card k → ∀ x : Fin 10→k,
      ternaryCubicDeltaStarData.eval x=0 → ¬ternaryCubicDeltaStarData.singular x →
      ∃ i j : Fin 10,i≠j ∧ ∃ J : Fin 8→Fin 10,
        (∀ l,l≠i→l≠j→∃ k,J k=l) ∧ (∀ k,J k≠i ∧ J k≠j) ∧
        ((cubicTangentMatrix x).submatrix J id).det≠0 ∧
        ternaryCubicExplicitInvariantPair.gradA x i*ternaryCubicExplicitInvariantPair.gradB x j-
          ternaryCubicExplicitInvariantPair.gradA x j*ternaryCubicExplicitInvariantPair.gradB x i≠0 := by
  obtain ⟨N,hN⟩ := cubic_wedge_identity v₀ hInv
  refine ⟨N,?_⟩
  intro k _ _ h₂ h₃ hA hB hq x hz hs
  obtain ⟨i,j,hij⟩ := ternaryCubicExplicitInvariantPair.smoothInvariant_minor 2
    h₂ ternaryCubicAStar_homogeneous ternaryCubicBStar_homogeneous h₂ h₃ x hz hs
  have hne : i≠j := by intro h; subst j; exact hij (sub_self _)
  obtain ⟨c,hc,he⟩ := hN h₂ h₃ hA hB hq
  have hp := congrArg (eval x) (he i j)
  rw [cubicAugmentedPolynomial_eval,map_mul,eval_C] at hp
  have hq₀ : eval x (cubicInvariantMinorPolynomial i j)≠0 := by
    simpa [cubicInvariantMinorPolynomial,IntegralInvariantDiscriminant.gradA,
      IntegralInvariantDiscriminant.gradB] using hij
  have haug : (cubicAugment (cubicTangentMatrix x) (cubicBasisColumns i j)).det≠0 := by
    rw [hp]
    exact mul_ne_zero hc hq₀
  obtain ⟨J,hcover,hJ⟩ := cubic_complement_projection i j hne
  exact ⟨i,j,hne,J,hcover,hJ,cubicAugment_projection _ _ _ hne J hcover haug,hij⟩

end SelmerRank
