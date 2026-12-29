import SelmerRank.LocalPolynomialLift
import SelmerRank.InvariantFiberCount

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial Matrix
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Match two integral points in one residue fiber by a polynomial
orbit chart. The regular projected orbit Jacobian gives an exact
match on the free coordinates. The complementary invariant minor
then forces equality in the two remaining coordinates. -/
theorem invariantOrbit_local_lift (v : FinitePrime K) {n : ℕ}
    (P : Fin (n+2)→MvPolynomial (Fin n) (LocalIntegers v))
    (A B : MvPolynomial (Fin (n+2)) (LocalIntegers v))
    (z : Fin (n+2)→LocalIntegers v)
    (J : Fin n→Fin (n+2)) (i j : Fin (n+2)) (hij : i≠j)
    (hcover : ∀ l,l≠i→l≠j→∃ k,J k=l)
    (hres : ∀ l,z l-eval 0 (P l)∈localResidueIdeal v 1)
    (hA : ∀ t,eval (fun l=>eval t (P l)) A=eval z A)
    (hB : ∀ t,eval (fun l=>eval t (P l)) B=eval z B)
    (hjac : (Matrix.of fun k l=>eval (IsLocalRing.residue (LocalIntegers v) ∘ (0 : Fin n→LocalIntegers v))
      (pderiv l (MvPolynomial.map (IsLocalRing.residue (LocalIntegers v)) (P (J k))))).det≠0)
    (hminor : let φ := IsLocalRing.residue (LocalIntegers v)
      let x := φ ∘ z
      eval x (pderiv i (map φ A))*eval x (pderiv j (map φ B))-
        eval x (pderiv j (map φ A))*eval x (pderiv i (map φ B))≠0) :
    ∃ t : Fin n→LocalIntegers v,(∀ k,t k∈localResidueIdeal v 1) ∧
      ∀ l,eval t (P l)=z l := by
  let φ := IsLocalRing.residue (LocalIntegers v)
  let p := fun k=>P (J k)
  obtain ⟨t,ht,hval⟩ := regularPolynomial_local_lift v p 0 (fun k=>z (J k))
    (fun k=>hres (J k)) hjac
  let x := fun l=>eval t (P l)
  have hres₀ (l : Fin (n+2)) : φ (z l)=φ (eval 0 (P l)) := by
    have h := hres l
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at h
    exact h
  have hrt : φ ∘ t=φ ∘ (0 : Fin n→LocalIntegers v) := by
    funext k
    have h := ht k
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at h
    exact h
  have hred (l : Fin (n+2)) : φ (z l)=φ (x l) := by
    rw [hres₀ l]
    change φ (eval 0 (P l))=φ (eval t (P l))
    rw [MvPolynomial.map_eval,MvPolynomial.map_eval,hrt]
  have hslice (l : Fin (n+2)) : eval z (invariantSlice A B i j l)=eval x (invariantSlice A B i j l) := by
    by_cases hi : l=i
    · subst l
      simpa [invariantSlice,x] using (hA t).symm
    by_cases hj : l=j
    · subst l
      simpa [invariantSlice,hi,x] using (hB t).symm
    obtain ⟨k,hk⟩ := hcover l hi hj
    simp only [invariantSlice,ite_eq_right hi,ite_eq_right hj,eval_X]
    rw [←hk]
    exact (hval k).symm
  have he := regularPolynomial_local_unique (invariantSlice A B i j) z x hred hslice
    (invariantSlice_regular φ A B hij (φ ∘ z) hminor)
  refine ⟨t,fun k=>?_,fun l=>congrFun he.symm l⟩
  simpa using ht k

end SelmerRank
