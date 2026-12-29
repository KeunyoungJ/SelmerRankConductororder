import SelmerRank.RegularPolynomialImage
import SelmerRank.InvariantFiberGradient

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R] {n : ℕ}

def invariantSlice (A B : MvPolynomial (Fin n) R) (i j : Fin n) (l : Fin n) :
    MvPolynomial (Fin n) R := if l=i then A else if l=j then B else X l

theorem invariantSlice_regular {k : Type} [Field k] (φ : R→+*k)
    (A B : MvPolynomial (Fin n) R) {i j : Fin n} (hij : i≠j) (x : Fin n→k)
    (hminor : eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
      eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B))≠0) :
    (Matrix.of fun l m=>eval x (pderiv m (map φ (invariantSlice A B i j l)))).det≠0 := by
  intro hd
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hrow (l : Fin n) : ∑ m,eval x (pderiv m (map φ (invariantSlice A B i j l)))*v m=0 := congrFun he l
  have hrest (l : Fin n) (hi : l≠i) (hj : l≠j) : v l=0 := by
    have h := hrow l
    simp only [invariantSlice,ite_eq_right hi,ite_eq_right hj,map_X,pderiv_X] at h
    simpa [Pi.single_apply,ite_mul] using h
  have htwo (P : MvPolynomial (Fin n) k) :
      ∑ m,eval x (pderiv m P)*v m =
        eval x (pderiv i P)*v i+eval x (pderiv j P)*v j := by
    calc
      _ = ∑ m∈({i,j}:Finset (Fin n)),eval x (pderiv m P)*v m := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        have h := Finset.mem_insert.not.mp hm
        rw [hrest m (fun he=>hm (by simp [he])) (fun he=>hm (by simp [he])),mul_zero]
      _ = _ := by simp [hij]
  have hi := hrow i
  have hj := hrow j
  rw [invariantSlice,ite_eq_left rfl,htwo] at hi
  rw [invariantSlice,ite_eq_right hij.symm,ite_eq_left rfl,htwo] at hj
  have hi' : (eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
    eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B)))*v i=0 := by
    linear_combination eval x (pderiv j (map φ B))*hi-eval x (pderiv j (map φ A))*hj
  have hj' : (eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
    eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B)))*v j=0 := by
    linear_combination eval x (pderiv i (map φ A))*hj-eval x (pderiv i (map φ B))*hi
  apply hv
  funext l
  by_cases hli : l=i
  · rw [hli]
    exact (mul_eq_zero.mp hi').resolve_left hminor
  by_cases hlj : l=j
  · rw [hlj]
    exact (mul_eq_zero.mp hj').resolve_left hminor
  exact hrest l hli hlj

/-- A fixed regular invariant minor bounds the size of the fiber by
a constant times the number of assignments to n−2 free coordinates. -/
theorem invariantSlice_count (A B : MvPolynomial (Fin n) R) (i j : Fin n) (hij : i≠j) :
    ∃ M : ℕ, ∀ {k : Type} [Field k] [Fintype k] (φ : R→+*k) (a b : k)
      (S : Finset (Fin n→k)),
      (∀ x∈S,eval x (map φ A)=a ∧ eval x (map φ B)=b) →
      (∀ x∈S,eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
        eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B))≠0) →
      S.card≤M*(Fintype.card k)^(n-2) := by
  obtain ⟨M,hM⟩ := regularFiber_bound (invariantSlice A B i j)
  refine ⟨M,?_⟩
  intro k _ _ φ a b S hS hreg
  let f (x : Fin n→k) (l : Fin n) := eval x (map φ (invariantSlice A B i j l))
  have hcard : S.card≤M*(S.image f).card := by
    apply Finset.card_le_mul_card_image _ _
    intro y _
    apply hM φ y _
    · intro x hx l
      exact congrFun (Finset.mem_filter.mp hx).2 l
    · intro x hx
      exact invariantSlice_regular φ A B hij x (hreg x (Finset.mem_filter.mp hx).1)
  let J := (Finset.univ (α:=Fin n)).erase i |>.erase j
  let g (y : ↥(S.image f)) (l : ↥J) := y.val l.val
  have hi : Function.Injective g := by
    intro y z he
    obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp y.property
    obtain ⟨x',hx',hxz⟩ := Finset.mem_image.mp z.property
    apply Subtype.ext
    funext l
    rw [←hxy,←hxz]
    by_cases hli : l=i
    · subst l
      change eval x (map φ (invariantSlice A B i j i))=eval x' (map φ (invariantSlice A B i j i))
      rw [invariantSlice,ite_eq_left rfl]
      exact (hS x hx).1.trans (hS x' hx').1.symm
    by_cases hlj : l=j
    · subst l
      change eval x (map φ (invariantSlice A B i j j))=eval x' (map φ (invariantSlice A B i j j))
      rw [invariantSlice,ite_eq_right hij.symm,ite_eq_left rfl]
      exact (hS x hx).2.trans (hS x' hx').2.symm
    · have hl : l∈J := by simp [J,hli,hlj]
      exact (congrFun hxy l).trans ((congrFun he ⟨l,hl⟩).trans (congrFun hxz l).symm)
  have hj : J.card=n-2 := by
    rw [Finset.card_erase_of_mem (by simp [hij.symm]),Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have h := Fintype.card_le_of_injective g hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,hj] at h
  exact hcard.trans (Nat.mul_le_mul_left M h)

/-- Union over the finitely many choices of a regular minor. -/
theorem invariantRegularFiber_bound (A B : MvPolynomial (Fin n) R) :
    ∃ M : ℕ, ∀ {k : Type} [Field k] [Fintype k] (φ : R→+*k) (a b : k)
      (S : Finset (Fin n→k)),
      (∀ x∈S,eval x (map φ A)=a ∧ eval x (map φ B)=b) →
      (∀ x∈S,∃ i j : Fin n,eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
        eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B))≠0) →
      S.card≤M*(Fintype.card k)^(n-2) := by
  let J := (Finset.univ (α:=Fin n×Fin n)).filter fun p=>p.1≠p.2
  choose M hM using fun i : ↥J=>invariantSlice_count A B i.val.1 i.val.2 (Finset.mem_filter.mp i.property).2
  refine ⟨∑ i : J,M i,?_⟩
  intro k _ _ φ a b S hS hreg
  let T (ij : ↥J) := S.filter fun x=>eval x (pderiv ij.val.1 (map φ A))*eval x (pderiv ij.val.2 (map φ B))-
      eval x (pderiv ij.val.2 (map φ A))*eval x (pderiv ij.val.1 (map φ B))≠0
  have hcover : S⊆Finset.univ.biUnion T := by
    intro x hx
    obtain ⟨i,j,hij⟩ := hreg x hx
    have hne : i≠j := by intro he; subst j; simp at hij
    exact Finset.mem_biUnion.mpr ⟨⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩,
      Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hij⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hcover
    _ ≤ ∑ ij : J,(T ij).card := Finset.card_biUnion_le
    _ ≤ ∑ ij : J,M ij*(Fintype.card k)^(n-2) :=
      Finset.sum_le_sum fun ij _=>hM ij φ a b (T ij)
        (fun x hx=>hS x (Finset.mem_filter.mp hx).1) (fun x hx=>(Finset.mem_filter.mp hx).2)
    _ = _ := by rw [Finset.sum_mul]


namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

theorem smoothInvariantFiber_count (d : ℕ)
    (hA : I.A.IsHomogeneous (2*d)) (hB : I.B.IsHomogeneous (3*d)) :
    ∃ M : ℕ, ∀ {k : Type} [Field k] [Fintype k] (_hd : (d:k)≠0)
      (_h₂ : (2:k)≠0) (_h₃ : (3:k)≠0) (a b : k) (S : Finset (Fin (n+1)→k)),
      (∀ x∈S,I.evalA x=a ∧ I.evalB x=b) →
      (∀ x∈S,D.eval x=0 ∧ ¬D.singular x) →
      S.card≤M*(Fintype.card k)^(n+1-2) := by
  obtain ⟨M,hM⟩ := invariantRegularFiber_bound I.A I.B
  refine ⟨M,?_⟩
  intro k _ _ hd h₂ h₃ a b S hS hreg
  exact hM (Int.castRingHom k) a b S hS (fun x hx=>
    I.smoothInvariant_minor d hd hA hB h₂ h₃ x (hreg x hx).1 (hreg x hx).2)

end IntegralInvariantDiscriminant

end SelmerRank
