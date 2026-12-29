import SelmerRank.InvariantFiberCount
import SelmerRank.RepresentationCosetProductBound

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank
variable {R T : Type} [CommRing R] [CommRing T] {n : ℕ}

/-- Pack the residue images of distinct integral orbits into one regular
invariant fiber. The field, charts' specialization and the exact
invariant values can all vary. Disjointness is the local lifting
obligation. The constants depend only on the fixed polynomials. -/
theorem smoothOrbitCounting_bound (A B : MvPolynomial (Fin (n+2)) R)
    {ι : Type} [Fintype ι]
    (P : ι→Fin (n+2)→MvPolynomial (Fin n) T) :
    ∃ C D : ℕ, ∀ {k : Type} [Field k] [Fintype k] (φ : R→+*k) (a b : k)
      {O : Type} [Fintype O] (chart : O→ι) (ψ : O→T→+*k)
      (J : O→Fin n→Fin (n+2)) (t₀ : O→Fin n→k),
      2*D<Fintype.card k →
      (∀ o,(Matrix.of fun i j=>eval (t₀ o)
        (pderiv j (map (ψ o) (P (chart o) (J o i))))).det≠0) →
      (∀ o t,let x := fun i=>eval t (map (ψ o) (P (chart o) i))
        eval x (map φ A)=a ∧ eval x (map φ B)=b ∧
        ∃ i j,eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
          eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B))≠0) →
      (∀ o o',o≠o'→∀ t t' : Fin n→k,
        (fun i=>eval t (map (ψ o) (P (chart o) i))) ≠
        (fun i=>eval t' (map (ψ o') (P (chart o') i)))) →
      Fintype.card O≤C := by
  obtain ⟨N,hN⟩ := invariantRegularFiber_bound A B
  choose M D hMD using fun j : ι×(Fin n→Fin (n+2))=>
    regularPolynomialImage_bound (fun i=>P j.1 (j.2 i))
  let M₀ := ∑ j,M j
  let D₀ := ∑ j,D j
  refine ⟨2*M₀*N,D₀,?_⟩
  intro k _ _ φ a b O _ chart ψ J t₀ hq hj hgood hdisj
  let f (o : O) (t : Fin n→k) (i : Fin (n+2)) := eval t (map (ψ o) (P (chart o) i))
  let U (o : O) := Finset.univ.image (f o)
  let S := Finset.univ.biUnion U
  let q := Fintype.card k
  have hqpos : 0<q := Fintype.card_pos
  have hU (o : O) : q^n≤2*M₀*(U o).card := by
    let j := (chart o,J o)
    have hm : M j≤M₀ := Finset.single_le_sum (fun i _=>Nat.zero_le (M i)) (Finset.mem_univ j)
    have hd : D j≤D₀ := Finset.single_le_sum (fun i _=>Nat.zero_le (D i)) (Finset.mem_univ j)
    have h := hMD j (ψ o) (t₀ o) (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hd) hq) (hj o)
    have he : (Finset.univ.image (fun t : Fin n→k=>fun i=>f o t (J o i))) =
        (U o).image (fun x i=>x (J o i)) := by
      simp [U,Finset.image_image,Function.comp_def]
    change q^n≤2*M j*(Finset.univ.image (fun t : Fin n→k=>fun i=>f o t (J o i))).card at h
    rw [he] at h
    exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) Finset.card_image_le)
  have hS : S.card≤N*q^n := by
    have h := hN φ a b S
    have hmem (x : Fin (n+2)→k) (hx : x∈S) :
        eval x (map φ A)=a ∧ eval x (map φ B)=b ∧
        ∃ i j,eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
          eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B))≠0 := by
      obtain ⟨o,_,ho⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ho
      exact hgood o t
    simpa using h (fun x hx=>⟨(hmem x hx).1,(hmem x hx).2.1⟩)
      (fun x hx=>(hmem x hx).2.2)
  have hpair : (↑(Finset.univ : Finset O) : Set O).PairwiseDisjoint U := by
    intro o _ o' _ hne
    change Disjoint (U o) (U o')
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hx
    obtain ⟨t',_,ht'⟩ := Finset.mem_image.mp hy
    exact hdisj o o' hne t t' (ht.trans ht'.symm)
  have hsum : Fintype.card O*q^n≤2*M₀*S.card := by
    rw [show S.card=∑ o,(U o).card from Finset.card_biUnion hpair,Finset.mul_sum]
    calc
      _ = ∑ _ : O,q^n := by simp
      _ ≤ _ := Finset.sum_le_sum fun o _=>hU o
  have hb : Fintype.card O*q^n≤(2*M₀*N)*q^n :=
    hsum.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*M₀) hS)
  exact Nat.le_of_mul_le_mul_right hb (pow_pos hqpos _)

end SelmerRank
