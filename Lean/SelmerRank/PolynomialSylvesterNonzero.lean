import SelmerRank.PolynomialSylvester

set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

theorem polynomialSylvester_commonRoot (m n : ℕ) (p q : F[X])
    (hp : p.natDegree≤m) (hq : q.natDegree≤n) (hmn : 0<n+m)
    (t : F) (htp : p.eval t=0) (htq : q.eval t=0) :
    (polynomialSylvester m n p q).det=0 := by
  let A := polynomialSylvester m n p q
  let w : Fin (n+m) → F := fun i=>t^i.val
  have hw : w  ⟨0,hmn⟩ =1 := pow_zero _
  have hrow : w ᵥ* A=0 := by
    funext j
    rw [show (w ᵥ* A) j = _ from polynomialSylvester_vecMul_eval m n p q hp hq t j]
    simp [htp,htq]
  by_contra hd
  have hi : Function.Injective (fun x : Fin (n+m) → F => x ᵥ* A) :=
    Matrix.vecMul_injective_iff.mpr
      ((Matrix.nonsingular_iff_det_ne_zero.mpr hd).linearIndependent_row)
  have he := hi (hrow.trans (Matrix.zero_vecMul _).symm)
  rw [he] at hw
  exact zero_ne_one hw

theorem polynomialSylvester_det_ne_zero_of_isCoprime (m n : ℕ) (hm : 0<m) (hn : 0<n)
    (p q : F[X]) (hp : p.natDegree=m) (hq : q.natDegree=n)
    (hcop : IsCoprime p q) : (polynomialSylvester m n p q).det≠0 := by
  let A := polynomialSylvester m n p q
  have hp0 : p≠0 := by intro h; simp [h] at hp; omega
  have hq0 : q≠0 := by intro h; simp [h] at hq; omega
  have hkernel (w : Fin (n+m) → F) (hw : A *ᵥ w=0) : w=0 := by
    let u := coefficientVectorPolynomial (fun j : Fin n=>w (j.castAdd m))
    let v := coefficientVectorPolynomial (fun j : Fin m=>w (j.natAdd n))
    have hu : u.natDegree≤n-1 := coefficientVectorPolynomial_degree _
    have hv : v.natDegree≤m-1 := coefficientVectorPolynomial_degree _
    have he : u*p+v*q=0 := by
      have hd : (u*p+v*q).natDegree<n+m := by
        have h₁ := natDegree_mul_le_of_le hu hp.le
        have h₂ := natDegree_mul_le_of_le hv hq.le
        have h := natDegree_add_le_of_le h₁ h₂
        omega
      ext k
      by_cases hk : k<n+m
      · have hh := polynomialSylvester_mulVec m n p q w ⟨k,hk⟩
        change (A *ᵥ w) ⟨k,hk⟩ = (u*p+v*q).coeff k at hh
        rw [hw] at hh
        exact hh.symm
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : (u*p+v*q).natDegree<k),coeff_zero]
    have hdvd : p ∣ v*q := ⟨-u,by linear_combination he⟩
    have hv0 : v=0 := by
      by_contra hvn
      have h := natDegree_le_of_dvd (hcop.dvd_of_dvd_mul_right hdvd) hvn
      omega
    have hu0 : u=0 := by
      rw [hv0,zero_mul,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right hp0
    have h₁ := coefficientVectorPolynomial_injective (R:=F) n (hu0.trans (coefficientVectorPolynomial_zero n).symm)
    have h₂ := coefficientVectorPolynomial_injective (R:=F) m (hv0.trans (coefficientVectorPolynomial_zero m).symm)
    funext i
    by_cases hi : i.val<n
    · let j : Fin n := ⟨i.val,hi⟩
      have hj : j.castAdd m=i := Fin.ext rfl
      have h := congrFun h₁ j
      simpa only [hj,Pi.zero_apply] using h
    · let j : Fin m := ⟨i.val-n,by omega⟩
      have hj : j.natAdd n=i := Fin.ext (by dsimp [j]; omega)
      have h := congrFun h₂ j
      simpa only [hj,Pi.zero_apply] using h
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  rw [← Matrix.mulVec_injective_iff]
  intro w z hwz
  have hh : A *ᵥ (w-z)=0 := by rw [Matrix.mulVec_sub,hwz,sub_self]
  exact sub_eq_zero.mp (hkernel _ hh)

end SelmerRank
