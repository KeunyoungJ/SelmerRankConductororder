import SelmerRank.RegularPolynomialFiber
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank
variable {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ}

/-- The divided-difference matrix is invertible over the local ring when
the reduced Jacobian is invertible. Two points of the same regular
residue fiber with the same polynomial values are therefore equal. -/
theorem regularPolynomial_local_unique (p : Fin n → MvPolynomial (Fin n) A)
    (a b : Fin n → A)
    (hres : ∀ i, IsLocalRing.residue A (a i)=IsLocalRing.residue A (b i))
    (hval : ∀ i, eval a (p i)=eval b (p i))
    (hjac : (Matrix.of fun i j => eval (IsLocalRing.residue A ∘ a)
      (pderiv j (MvPolynomial.map (IsLocalRing.residue A) (p i)))).det≠0) :
    a=b := by
  choose d hd using fun i => boundedDifference (p i)
  choose G hdeg hder hdiff using fun i => hd i (RingHom.id A) a
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j=>eval b (G i j)
  have he : (IsLocalRing.residue A).mapMatrix M =
      Matrix.of fun i j=>eval (IsLocalRing.residue A ∘ a)
        (pderiv j (MvPolynomial.map (IsLocalRing.residue A) (p i))) := by
    ext i j
    change IsLocalRing.residue A (eval b (G i j))=_
    rw [MvPolynomial.map_eval,show IsLocalRing.residue A ∘ b=IsLocalRing.residue A ∘ a from
      funext fun i=>(hres i).symm,← MvPolynomial.map_eval,hder i j]
    simp [pderiv_map,MvPolynomial.map_eval]
  have hu : IsUnit M.det := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [RingHom.map_det,he]
    exact hjac)
  have hz : M.mulVec (b-a)=0 := by
    funext i
    change (∑ j,eval b (G i j)*(b j-a j))=0
    rw [← hdiff i b]
    simpa using sub_eq_zero.mpr (hval i).symm
  have hzero : b-a=0 := by
    calc
      b-a = (1 : Matrix (Fin n) (Fin n) A).mulVec (b-a) := by simp
      _ = (M⁻¹*M).mulVec (b-a) := by rw [Matrix.nonsing_inv_mul M hu]
      _ = 0 := by rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  exact (sub_eq_zero.mp hzero).symm


/-- Polynomial differences preserve every coefficient ideal. -/
theorem polynomial_eval_sub_mem (I : Ideal A) (p : MvPolynomial (Fin n) A)
    (a b : Fin n→A) (h : ∀ i,b i-a i∈I) :
    eval b p-eval a p∈I := by
  obtain ⟨_,hd⟩ := boundedDifference p
  obtain ⟨g,_,_,hg⟩ := hd (RingHom.id A) a
  have he : eval b p-eval a p=∑ i,eval b (g i)*(b i-a i) := by
    simpa using hg b
  rw [he]
  exact I.sum_mem fun i _=>I.mul_mem_left _ (h i)

/-- A first-order expansion with the full remainder in the square of
the ideal, including the mixed monomials. -/
theorem polynomial_Taylor_mem_sq (I : Ideal A) (p : MvPolynomial (Fin n) A)
    (a b : Fin n→A) (h : ∀ i,b i-a i∈I) :
    eval b p-eval a p-(∑ i,eval a (pderiv i p)*(b i-a i))∈I^2 := by
  obtain ⟨_,hd⟩ := boundedDifference p
  obtain ⟨g,_,hga,hgb⟩ := hd (RingHom.id A) a
  have hder (i : Fin n) : eval a (g i)=eval a (pderiv i p) := by simpa only [MvPolynomial.map_id] using hga i
  have he : eval b p-eval a p=∑ i,eval b (g i)*(b i-a i) := by simpa using hgb b
  rw [he,←Finset.sum_sub_distrib]
  simp_rw [←hder,←sub_mul,pow_two]
  exact (I*I).sum_mem fun i _=>Ideal.mul_mem_mul (polynomial_eval_sub_mem I (g i) a b h) (h i)

/-- A Newton correction over a local ring with invertible residue
Jacobian. The correction lies in I and the new error lies in I².
Iteration and completeness are separate convergence obligations. -/
theorem regularPolynomial_newton_step (I : Ideal A) (p : Fin n→MvPolynomial (Fin n) A)
    (a y : Fin n→A) (herr : ∀ i,y i-eval a (p i)∈I)
    (hjac : (Matrix.of fun i j=>eval (IsLocalRing.residue A ∘ a)
      (pderiv j (MvPolynomial.map (IsLocalRing.residue A) (p i)))).det≠0) :
    ∃ b : Fin n→A,(∀ i,b i-a i∈I) ∧ (∀ i,y i-eval b (p i)∈I^2) := by
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j=>eval a (pderiv j (p i))
  have he : (IsLocalRing.residue A).mapMatrix M=
      Matrix.of fun i j=>eval (IsLocalRing.residue A ∘ a)
        (pderiv j (MvPolynomial.map (IsLocalRing.residue A) (p i))) := by
    ext i j
    change IsLocalRing.residue A (eval a (pderiv j (p i))) =
      eval (IsLocalRing.residue A ∘ a) (pderiv j (MvPolynomial.map (IsLocalRing.residue A) (p i)))
    rw [MvPolynomial.map_eval,pderiv_map]
  have hu : IsUnit M.det := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    rw [RingHom.map_det,he]
    exact hjac)
  let e := fun i=>y i-eval a (p i)
  let δ := M⁻¹.mulVec e
  have hδ (i : Fin n) : δ i∈I := by
    change ∑ j, M⁻¹ i j * (y j-eval a (p j))∈I
    exact I.sum_mem fun j _=>I.mul_mem_left _ (herr j)
  have hMδ : M.mulVec δ=e := by
    dsimp [δ]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hu,Matrix.one_mulVec]
  let b := a+δ
  have hb (i : Fin n) : b i-a i=δ i := by simp [b]
  refine ⟨b,fun i=> (hb i).symm ▸ hδ i,fun i=>?_⟩
  have h := polynomial_Taylor_mem_sq I (p i) a b (fun j=> (hb j).symm ▸ hδ j)
  have hsum : ∑ j,eval a (pderiv j (p i))*(b j-a j)=y i-eval a (p i) := by
    simp_rw [hb]
    exact congrFun hMδ i
  rw [hsum] at h
  have he' : y i-eval b (p i)= -(eval b (p i)-eval a (p i)-(y i-eval a (p i))) := by ring
  rw [he']
  exact (I^2).neg_mem h

end SelmerRank
