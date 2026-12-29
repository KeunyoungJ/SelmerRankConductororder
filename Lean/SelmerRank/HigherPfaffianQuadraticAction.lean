import SelmerRank.HigherPfaffianQuadraticRows
import SelmerRank.HigherPfaffianRowInvariant

/-! Linear substitution on the fifteen quadratic monomials.
The off-diagonal rows change first. The square row can be changed
last since the resulting off-diagonal row is already available. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix Polynomial
open scoped Classical
namespace SelmerRank.HigherSiegel

def quadraticMatrix {R : Type} [CommRing R] (G : Matrix (Fin 5) (Fin 5) R) :
    Matrix (Fin 15) (Fin 15) R :=
  fun i => orderedQuadraticCoeff (fun a b => G (pfaffianQuadraticMonomial i).1 a *
    G (pfaffianQuadraticMonomial i).2 b)

theorem quadratic_matrix_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : Matrix (Fin 5) (Fin 5) R) :
    (quadraticMatrix G).map φ = quadraticMatrix (G.map φ) := by
  ext i j
  simp [quadraticMatrix,orderedQuadraticCoeff,Matrix.map_apply]
  split <;> simp

variable {F : Type} [Field F]

theorem quadratic_matrix_apply (G : Matrix (Fin 5) (Fin 5) F) (u : Fin 5 → F) :
    quadraticMatrix G *ᵥ quadraticVec u = quadraticVec (G *ᵥ u) := by
  funext i
  rw [mulVec,quadraticMatrix,quadratic_row]
  simp only [quadraticVec,mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem quadratic_matrix_one :
    quadraticMatrix (1 : Matrix (Fin 5) (Fin 5) F) = 1 := by
  apply quadratic_vec_injective
  intro u
  rw [quadratic_matrix_apply,one_mulVec,one_mulVec]

theorem quadratic_matrix_mul (G H : Matrix (Fin 5) (Fin 5) F) :
    quadraticMatrix (G*H) = quadraticMatrix G * quadraticMatrix H := by
  apply quadratic_vec_injective
  intro u
  rw [←mulVec_mulVec _ (quadraticMatrix G) (quadraticMatrix H),quadratic_matrix_apply,quadratic_matrix_apply,
    quadratic_matrix_apply,mulVec_mulVec]

theorem quadratic_find (a b : Fin 5) :
    ∃ k : Fin 15, (pfaffianQuadraticMonomial k = (a,b) ∨ pfaffianQuadraticMonomial k = (b,a)) := by
  fin_cases a <;> fin_cases b <;> decide

theorem quadratic_pair (u : Fin 5 → F) (a b : Fin 5) (k : Fin 15)
    (h : pfaffianQuadraticMonomial k = (a,b) ∨ pfaffianQuadraticMonomial k = (b,a)) :
    quadraticVec u k = u a * u b := by
  unfold quadraticVec
  rcases h with h|h
  · rw [h]
  · rw [h]; exact mul_comm _ _

theorem quadratic_uniq (a : Fin 5) (k l : Fin 15)
    (hk : pfaffianQuadraticMonomial k = (a,a)) (hl : pfaffianQuadraticMonomial l = (a,a)) :
    k = l := by
  have hi : Function.Injective pfaffianQuadraticMonomial := by decide
  exact hi (hk.trans hl.symm)

theorem quadratic_unchanged (i j : Fin 5) (t : F) (u : Fin 5 → F) (a : Fin 5) :
    (transvection i j t *ᵥ u) a = u a + if a=i then t*u j else 0 := by
  rw [transvection,add_mulVec,one_mulVec,single_mulVec,Pi.add_apply]
  simp [Function.update_apply]


theorem quadratic_transvection_det (i j : Fin 5) (hij : i ≠ j) (t : F) :
    (quadraticMatrix (transvection i j t)).det = 1 := by
  obtain ⟨k,hk⟩ := quadratic_find i i
  have hk' : pfaffianQuadraticMonomial k = (i,i) := or_self_iff.mp hk
  let S := {l : Fin 15 | (pfaffianQuadraticMonomial l).1 ≠ i ∧ (pfaffianQuadraticMonomial l).2 ≠ i}
  let A := quadraticMatrix (transvection i j t)
  let B := A.updateRow k ((1 : Matrix (Fin 15) (Fin 15) F) k)
  have h₁ : B.det = 1 := by
    rw [←det_one (n:=Fin 15)]
    apply quadratic_row_det S
    · intro l hl u
      have hne : l ≠ k := fun e => by subst l; exact hl.1 (congrArg Prod.fst hk')
      change B l ⬝ᵥ _ = _
      rw [show B l = A l from updateRow_ne hne,←mulVec,quadratic_matrix_apply,one_mulVec]
      simp [quadraticVec,quadratic_unchanged,hl.1,hl.2]
    · intro l hl
      by_cases he : l = k
      · subst l
        exact ⟨0,fun _ _ => rfl,fun u => by change B k ⬝ᵥ _ = _; rw [show B k = (1 : Matrix (Fin 15) (Fin 15) F) k from updateRow_self,zero_dotProduct,add_zero]; rfl⟩
      let a := (pfaffianQuadraticMonomial l).1
      let b := (pfaffianQuadraticMonomial l).2
      have hw : a = i ∨ b = i := by
        by_contra hn
        exact hl ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
      have hn : ¬(a = i ∧ b = i) := fun h => he (quadratic_uniq i l k (Prod.ext h.1 h.2) hk')
      let d := if a=i then b else a
      have hd : d ≠ i := by unfold d; split <;> grind
      obtain ⟨m,hm⟩ := quadratic_find j d
      have hs : m ∈ S := by
        unfold S
        rcases hm with e|e <;> simp [e,hij.symm,hd]
      refine ⟨Pi.single m t,fun n hn => by simp [show n ≠ m from fun h => hn (h.symm ▸ hs)],fun u => ?_⟩
      change B l ⬝ᵥ _ = _
      rw [show B l = A l from updateRow_ne he,←mulVec,quadratic_matrix_apply,one_mulVec,single_dotProduct,
        quadratic_pair u j d m hm]
      unfold quadraticVec
      rw [quadratic_unchanged,quadratic_unchanged]
      change (u a + if a=i then t*u j else 0) * (u b + if b=i then t*u j else 0) = u a * u b + _
      rcases hw with hw|hw
      · simp [hw,show b ≠ i from fun h => hn ⟨hw,h⟩,d]; ring
      · simp [hw,show a ≠ i from fun h => hn ⟨h,hw⟩,d]; ring
  obtain ⟨m,hm⟩ := quadratic_find i j
  obtain ⟨n,hn⟩ := quadratic_find j j
  have hm' : m ≠ k := fun e => by
    subst m
    rw [hk'] at hm
    exact hij (by rcases hm with h|h; exact congrArg Prod.snd h; exact congrArg Prod.fst h)
  have hn' : n ≠ k := fun e => by
    subst n
    rw [hk'] at hn
    exact hij (congrArg Prod.fst (or_self_iff.mp hn))
  let c : Fin 15 → F := Pi.single k (1:F) + Pi.single m (2*t) + Pi.single n (-t^2)
  have h₂ : A k = ∑ l, c l • B l := by
    apply sub_eq_zero.mp
    apply quadratic_vec_span
    intro u
    rw [sub_dotProduct,sub_eq_zero,sum_dotProduct]
    simp only [smul_dotProduct,smul_eq_mul]
    change (A *ᵥ quadraticVec u) k = c ⬝ᵥ (B *ᵥ quadraticVec u)
    rw [quadratic_matrix_apply]
    unfold c
    rw [add_dotProduct,add_dotProduct,single_dotProduct,single_dotProduct,single_dotProduct]
    have hb : B k = (1 : Matrix (Fin 15) (Fin 15) F) k := updateRow_self
    have hbm : B m = A m := updateRow_ne hm'
    have hbn : B n = A n := updateRow_ne hn'
    change _ = 1 * (B k ⬝ᵥ _) + 2*t * (B m ⬝ᵥ _) + (-t^2) * (B n ⬝ᵥ _)
    rw [hb,hbm,hbn,←mulVec,one_mulVec,←mulVec,quadratic_matrix_apply,
      ←mulVec,quadratic_matrix_apply,quadratic_pair _ i i _ hk,
      quadratic_pair _ i i _ hk,quadratic_pair _ i j _ hm,quadratic_pair _ j j _ hn]
    rw [quadratic_unchanged,quadratic_unchanged]
    simp [hij.symm]
    ring
  have h₃ : A = B.updateRow k (∑ l, c l • B l) := by
    rw [←h₂]
    unfold B
    ext l a
    by_cases h : l = k
    · subst l; rw [updateRow_self]
    · rw [updateRow_ne h,updateRow_ne h]
  change A.det = 1
  rw [h₃,det_updateRow_sum,h₁]
  simp [c,hm'.symm,hn'.symm]

end SelmerRank.HigherSiegel
