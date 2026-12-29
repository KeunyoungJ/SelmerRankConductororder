import SelmerRank.HigherLowLift
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! The quadratic form on a symmetric four-by-four matrix is
irreducible in rank at least three. Use the polar form to rule out
products of two affine linear factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]

def quadricEquation (M : Matrix (Fin 4) (Fin 4) F) : MvPolynomial (Fin 4) F :=
  ∑ i, ∑ j, C (M i j)*X i*X j

theorem quadric_equation_eval (M : Matrix (Fin 4) (Fin 4) F) (u : Fin 4 → F) :
    eval u (quadricEquation M) = u ⬝ᵥ (M *ᵥ u) := by
  simp only [quadricEquation,map_sum,map_mul,eval_C,eval_X,mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadric_equation_degree (M : Matrix (Fin 4) (Fin 4) F) :
    (quadricEquation M).totalDegree ≤ 2 := by
  unfold quadricEquation
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add_right (totalDegree_mul _ _) _).trans
  simp

theorem affine_linear_eval (p : MvPolynomial (Fin 4) F) (hp : p.totalDegree ≤ 1) :
    ∃ (a : F) (u : Fin 4 → F), ∀ x, eval x p = a + u ⬝ᵥ x := by
  let u := fun i => p.coeff (Finsupp.single i 1)
  let a := p.coeff 0
  have he : p = C a + ∑ i, C (u i)*X i := by
    ext d
    rw [show (C a + ∑ i, C (u i)*X i).coeff d = (C a).coeff d + (∑ i, C (u i)*X i).coeff d from rfl]
    simp only [coeff_C,coeff_sum,C_mul_X_eq_monomial,coeff_monomial]
    by_cases hd : d = 0
    · subst d
      simp [a]
    rw [ite_eq_right (Ne.symm hd), zero_add]
    by_cases hh : d.degree = 1
    · obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hh
      simp [u,Finsupp.single_eq_single_iff]
    have hw : 1 < d.degree := by
      have hx : d.degree ≠ 0 := fun h => hd (by simpa [Finsupp.degree_eq_zero_iff] using h)
      omega
    rw [coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hw)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right fun he => hh (by rw [←he,Finsupp.degree_single])
  refine ⟨a,u,fun x => ?_⟩
  rw [he]
  simp [dotProduct]


theorem quadric_polar (M : Matrix (Fin 4) (Fin 4) F) (hM : M.transpose = M)
    (x y : Fin 4 → F) :
    eval (x+y) (quadricEquation M) - eval x (quadricEquation M) - eval y (quadricEquation M) =
      2 * (x ⬝ᵥ (M *ᵥ y)) := by
  have hs : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_mulVec,←transpose_transpose M,vecMul_transpose,transpose_transpose,hM,
      dotProduct_comm]
  rw [quadric_equation_eval,quadric_equation_eval,quadric_equation_eval,mulVec_add,
    add_dotProduct,dotProduct_add,dotProduct_add,hs]
  ring

theorem quadric_equation_inj (h₂ : 2 ≠ (0:F)) {M N : Matrix (Fin 4) (Fin 4) F}
    (hM : M.transpose = M) (hN : N.transpose = N)
    (he : quadricEquation M = quadricEquation N) : M = N := by
  ext i j
  have hp := quadric_polar M hM (Pi.single i 1) (Pi.single j 1)
  rw [he,quadric_polar N hN] at hp
  simpa [single_dotProduct,mulVec_single_one] using (mul_left_cancel₀ h₂ hp).symm

theorem quadric_equation_nonzero (h₂ : 2 ≠ (0:F)) {M : Matrix (Fin 4) (Fin 4) F}
    (hM : M.transpose = M) (hr : 3 ≤ M.rank) : quadricEquation M ≠ 0 := by
  intro hz
  have he : M = 0 := quadric_equation_inj h₂ hM (transpose_zero) (by
    rw [hz]
    simp [quadricEquation])
  rw [he,rank_zero] at hr
  omega

theorem quadric_rank_factor (h₂ : 2 ≠ (0:F)) {M : Matrix (Fin 4) (Fin 4) F}
    (hM : M.transpose = M) {p q : MvPolynomial (Fin 4) F} (he : quadricEquation M = p*q)
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) : M.rank ≤ 2 := by
  obtain ⟨a,u,hu⟩ := affine_linear_eval p hp
  obtain ⟨b,v,hv⟩ := affine_linear_eval q hq
  have hab : a*b = 0 := by
    have h := congrArg (eval 0) he
    rw [quadric_equation_eval,map_mul,hu,hv,dotProduct_zero,dotProduct_zero,add_zero,add_zero,mulVec_zero,zero_dotProduct] at h
    exact h.symm
  let A : Matrix (Fin 4) (Fin 2) F := Matrix.of fun i j => ![u i,v i] j
  let B : Matrix (Fin 2) (Fin 4) F := Matrix.of fun i j => ![v j,u j] i
  have h : (2:F) • M = A * B := by
    ext i j
    have ht := quadric_polar M hM (Pi.single i 1) (Pi.single j 1)
    rw [he] at ht
    simp only [map_mul,hu,hv,dotProduct_add,dotProduct_single,mul_one,single_dotProduct,
      one_mul,mulVec_single_one] at ht
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two]
    change 2 * M i j = u i * v j + v i * u j
    change _ = 2 * M i j at ht
    linear_combination -ht - hab
  rw [←rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero h₂),h]
  exact (rank_mul_le_left A B).trans (rank_le_width A)


theorem quadric_irreducible (h₂ : 2 ≠ (0:F)) {M : Matrix (Fin 4) (Fin 4) F}
    (hM : M.transpose = M) (hr : 3 ≤ M.rank) : Irreducible (quadricEquation M) := by
  have hn := quadric_equation_nonzero h₂ hM hr
  have hu {p : MvPolynomial (Fin 4) F} (hp : p ≠ 0) (h : ¬ IsUnit p) :
      0 < p.totalDegree := by
    by_contra! hz
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    apply h
    exact isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr
      (fun hw => hp (by rw [he,hw,map_zero])), he⟩
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := isUnit_iff_eq_C_of_isReduced.mp h
    apply ha.ne_zero
    have hw := congrArg (eval 0) he
    rw [quadric_equation_eval,mulVec_zero,dotProduct_zero,eval_C] at hw
    exact hw.symm
  · intro p q he
    by_contra! h
    have hp : p ≠ 0 := fun hz => hn (by rw [he,hz,zero_mul])
    have hq : q ≠ 0 := fun hz => hn (by rw [he,hz,mul_zero])
    have hd := quadric_equation_degree M
    rw [he,totalDegree_mul_of_isDomain hp hq] at hd
    have h₁ := hu hp h.1
    have h₂' := hu hq h.2
    have hw := quadric_rank_factor h₂ hM he (by omega) (by omega)
    omega

theorem quadric_pderiv (M : Matrix (Fin 4) (Fin 4) F) (hM : M.transpose = M)
    (x : Fin 4 → F) (i : Fin 4) :
    eval x (pderiv i (quadricEquation M)) = 2 * (M *ᵥ x) i := by
  have hs (j : Fin 4) : M j i = M i j := congrArg (fun N => N i j) hM
  simp only [quadricEquation,map_sum,pderiv_mul,pderiv_C,pderiv_X,zero_mul,zero_add,
    map_add,map_mul,eval_C,eval_X,Pi.single_apply]
  simp [mulVec,dotProduct,Finset.sum_add_distrib,hs,two_mul]


theorem quadric_coprime (h₂ : 2 ≠ (0:F)) (Q P : Matrix (Fin 4) (Fin 4) F)
    (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hr : ∀ x y : F, x ≠ 0 ∨ y ≠ 0 → 3 ≤ (x • Q + y • P).rank) :
    IsRelPrime (quadricEquation Q) (quadricEquation P) := by
  have hq : 3 ≤ Q.rank := by simpa using hr 1 0 (Or.inl one_ne_zero)
  have hp : 3 ≤ P.rank := by simpa using hr 0 1 (Or.inr one_ne_zero)
  have h₁ := quadric_irreducible h₂ hQ hq
  rw [h₁.isRelPrime_iff_not_dvd]
  rintro ⟨p,he⟩
  have hu := ((quadric_irreducible h₂ hP hp).isUnit_or_isUnit he).resolve_left h₁.not_isUnit
  obtain ⟨a,_,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hm : P = a • Q := by
    apply quadric_equation_inj h₂ hP
    · rw [transpose_smul,hQ]
    rw [he,mul_comm]
    simp [quadricEquation,Finset.mul_sum,mul_assoc]
  have hw := hr (-a) 1 (Or.inr one_ne_zero)
  rw [hm,one_smul,neg_smul,neg_add_cancel,rank_zero] at hw
  omega

/-- Smooth point input for a coprime pencil in the form of Fisher–Sills,
Lemma 2.13(i) in the author manuscript. The Jacobian uses both equations. -/
def FisherSillsModel (k : Type) [Field k] [Finite k] : Prop :=
  2 ≠ (0:k) → ∀ Q P : Matrix (Fin 4) (Fin 4) k, Q.transpose = Q → P.transpose = P →
    let q := Q.map (algebraMap k (AlgebraicClosure k))
    let p := P.map (algebraMap k (AlgebraicClosure k))
    IsRelPrime (quadricEquation q) (quadricEquation p) →
    (∀ x y : AlgebraicClosure k, x ≠ 0 ∨ y ≠ 0 →
      (x • q + y • p).rank ≠ 1 ∧ (x • q + y • p).rank ≠ 2) →
    ∃ t : Fin 4 → k, t ≠ 0 ∧ eval t (quadricEquation Q) = 0 ∧ eval t (quadricEquation P) = 0 ∧
      ∃ i j, eval t (pderiv i (quadricEquation Q)) * eval t (pderiv j (quadricEquation P)) -
        eval t (pderiv j (quadricEquation Q)) * eval t (pderiv i (quadricEquation P)) ≠ 0

theorem fisher_sills_model {k : Type} [Field k] [Finite k] (h : FisherSillsModel k) :
    FisherSillsQuadricSmoothPoint k := by
  intro h₂ Q P hQ hP hr
  let φ := algebraMap k (AlgebraicClosure k)
  have h₂' : 2 ≠ (0:AlgebraicClosure k) := by
    rw [←map_ofNat φ]
    exact (map_ne_zero φ).mpr h₂
  have hq : (Q.map φ).transpose = Q.map φ := congrArg (fun M => M.map φ) hQ
  have hp : (P.map φ).transpose = P.map φ := congrArg (fun M => M.map φ) hP
  obtain ⟨t,ht,h₁,h₂t,i,j,hij⟩ := h h₂ Q P hQ hP
    (quadric_coprime h₂' _ _ hq hp hr) (by
      intro x y hxy
      have he := hr x y hxy
      exact ⟨by omega, by omega⟩)
  rw [quadric_equation_eval] at h₁ h₂t
  simp only [quadric_pderiv Q hQ,quadric_pderiv P hP] at hij
  refine ⟨t,ht,h₁,h₂t,i,j,fun he => hij ?_⟩
  linear_combination 4 * he

end SelmerRank.HigherRecord
