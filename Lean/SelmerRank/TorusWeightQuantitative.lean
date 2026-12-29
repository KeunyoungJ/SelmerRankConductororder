import SelmerRank.TorusDiscriminantSupport

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integerMatrix_leftInverse_bound (W : Matrix ι κ ℤ) (B : Matrix κ ι ℚ)
    (hB : B*W.map (Int.castRingHom ℚ)=1) (l : κ→ℤ) (T : ℕ)
    (hT : ∀ i,|(W*ᵥl) i|≤(T:ℤ)) (j : κ) :
    |(l j:ℚ)|≤(∑ i,|B j i|)*T := by
  let x : κ→ℚ := fun i=>l i
  let y : ι→ℚ := fun i=>(W*ᵥl) i
  have hy : W.map (Int.castRingHom ℚ)*ᵥx=y := by
    funext i
    change ∑ j,(W i j:ℚ)*(l j:ℚ)=(↑(∑ j,W i j*l j):ℚ)
    push_cast
    rfl
  have hx : B*ᵥy=x := by rw [← hy,Matrix.mulVec_mulVec,hB,Matrix.one_mulVec]
  have hj := congrFun hx j
  change ∑ i,B j i*y i=(l j:ℚ) at hj
  rw [← hj]
  calc
    _ ≤ ∑ i,|B j i*y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,|B j i| * T := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      change |((W*ᵥl) i:ℚ)|≤(T:ℚ)
      exact_mod_cast hT i
    _ = _ := by rw [Finset.sum_mul]

/-- Uniform quantitative denominator bound from the integer
weight-zero condition and the actual torus stabilizer condition.
The constant is independent of the local field. -/
theorem monomialWeight_uniform_bound (P : MvPolynomial ι ℤ) (w : ι→κ→ℤ)
    (hStable : TorusDiscriminantStability P w) (hzero : TorusWeightZero P w) :
    ∃ C : ℚ,0<C ∧ ∀ m∈P.support,∀ (l : κ→ℤ) (ν : ℕ),
      (∀ i∈m.support,-(ν:ℤ)≤torusWeightValue w l i)→
        ∀ j,|(l j:ℚ)|≤C*ν := by
  choose B hB using fun m : P.support=>monomialWeightMatrix_exists_leftInverse P w hStable m.val m.property
  let bsum (m : P.support) : ℚ := ∑ j : κ,∑ i : ↥m.val.support,|B m j i|
  let A : ℚ := ∑ m : P.support,bsum m
  let c : ℚ := (P.totalDegree+1:ℚ)
  have hA : 0≤A := Finset.sum_nonneg fun m _=>Finset.sum_nonneg fun j _=>
    Finset.sum_nonneg fun i _=>abs_nonneg _
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨(1+A)*c,by positivity,?_⟩
  intro m hm l ν hν j
  let m' : P.support := ⟨m,hm⟩
  let W := monomialWeightMatrix m w
  have hT : ∀ i,|(W*ᵥl) i|≤(((P.totalDegree+1)*ν:ℕ):ℤ) := by
    intro i
    exact_mod_cast monomialWeight_abs_bound P w hzero m hm l ν hν i.val i.property
  have h := integerMatrix_leftInverse_bound W (B m') (hB m') l ((P.totalDegree+1)*ν) hT j
  have hsingle : ∑ i : ↥m.support,|B m' j i|≤A := by
    calc
      _ ≤ ∑ k : κ,∑ i : ↥m.support,|B m' k i| :=
        Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun i _=>abs_nonneg _) (Finset.mem_univ j)
      _ = bsum m' := rfl
      _ ≤ A := Finset.single_le_sum (f:=bsum)
        (fun a _=>by unfold bsum; exact Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun i _=>abs_nonneg _) (Finset.mem_univ m')
  refine h.trans ?_
  push_cast
  change (∑ i : ↥m.support,|B m' j i|)*(c*ν)≤(1+A)*c*ν
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsingle.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

end SelmerRank
