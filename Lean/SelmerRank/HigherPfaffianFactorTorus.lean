import SelmerRank.HigherPfaffianFactorSL
import SelmerRank.HigherPfaffianFactorDegree

/-! The short section torus at 32 has an integral fifth root of its
character. After a central rescaling it is a uniform factor of two
times two special linear matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix Polynomial
open scoped Classical
namespace SelmerRank.HigherSiegel

theorem factor_torus (A B : ℚ) :
    ∃ G H : Matrix (Fin 5) (Fin 5) ℚ, G.det = 1 ∧ H.det = 1 ∧
      (fun i => 2 * pfaffianVectorTransform (SectionKernel.pfaffianSection A B) G H i) =
        SectionKernel.pfaffianSection (2^20*A) (2^30*B) := by
  let g : Fin 5 → ℚ := ![2^14,2^4,1/2,1/2^6,1/2^11]
  let h : Fin 5 → ℚ := ![2^10,2^5,1,1/2^5,1/2^10]
  refine ⟨diagonal g,diagonal h,?_,?_,?_⟩
  · norm_num [g,det_diagonal,Fin.prod_univ_succ]
  · norm_num [h,det_diagonal,Fin.prod_univ_succ]
  · funext i
    rw [pfaffianVectorTransform_diagonal]
    fin_cases i <;> norm_num [g,h,pfaffianTorusIndex,pfaffianIndexPair,SectionKernel.pfaffianSection] <;> ring

theorem factor_shift (hInv : FisherPfaffianRelativeInvariantInput)
    {p q : FactorPoly} (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (k : ℕ) (hp : ∀ (x : Fin 50 → ℚ) (t : ℚ),
      pathEval p (fun i => t * x i) = pathEval p x * t^k)
    (A B : ℚ) (hd : pfaffianDiscriminant (SectionKernel.pfaffianSection A B) ≠ 0) :
    pathEval p (SectionKernel.pfaffianSection (2^20*A) (2^30*B)) =
      pathEval p (SectionKernel.pfaffianSection A B) * 2^k := by
  obtain ⟨G,H,hg,hh,ht⟩ := factor_torus A B
  rw [←ht,hp,factor_both_sl hInv h _ hd G H hg hh]

theorem factor_axis (hInv : FisherPfaffianRelativeInvariantInput)
    {p q : FactorPoly} (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (k : ℕ) (hp : ∀ (x : Fin 50 → ℚ) (t : ℚ),
      pathEval p (fun i => t * x i) = pathEval p x * t^k)
    (A B : ℚ) (hd : pfaffianDiscriminant (SectionKernel.pfaffianSection A B) ≠ 0)
    (d n : ℕ) (he : 2^20*A = (2:ℚ)^d*A ∧ 2^30*B = (2:ℚ)^d*B)
    (hm : pfaffianDiscriminant (SectionKernel.pfaffianSection (X*C A) (X*C B)) =
      C (pfaffianDiscriminant (SectionKernel.pfaffianSection A B)) * X^n) :
    d ∣ k := by
  let z := SectionKernel.pfaffianSection A B
  let x := SectionKernel.pfaffianSection (X*C A) (X*C B)
  obtain ⟨_,hf⟩ := path_factor h x hd hm
  have hz (t : ℚ) : (fun i => (x i).eval t) = SectionKernel.pfaffianSection (t*A) (t*B) := by
    funext i
    fin_cases i <;> simp [x,SectionKernel.pfaffianSection] <;> exact mul_comm _ _
  have ht := hf ((2:ℚ)^d)
  rw [hz,hz,one_mul,one_mul,←he.1,←he.2,factor_shift hInv h k hp A B hd,←pow_mul] at ht
  have hne : pathEval p z ≠ 0 := by
    have he' : pathEval p z * pathEval q z = pfaffianDiscriminant z := by
      rw [←path_eval_disc,←h]
      exact (map_mul (MvPolynomial.eval₂Hom (algebraMap ℚ ℚ) z) p q).symm
    exact left_ne_zero_of_mul (he'.trans_ne hd)
  exact ⟨_,(pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective (mul_left_cancel₀ hne ht)⟩


theorem factor_degree (hInv : FisherPfaffianRelativeInvariantInput)
    {p q : FactorPoly} (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (k : ℕ) (hp : ∀ (x : Fin 50 → ℚ) (t : ℚ),
      pathEval p (fun i => t * x i) = pathEval p x * t^k) : 60 ∣ k := by
  have h₁ : 20 ∣ k := factor_axis hInv h k hp 1 0 (by norm_num [pfaffianSection_discriminant])
    20 3 (by simp) (by
      rw [pfaffianSection_discriminant,pfaffianSection_discriminant]
      simp only [map_mul,map_add,map_pow,map_ofNat,map_neg,map_zero,map_one]
      ring)
  have h₂ : 30 ∣ k := factor_axis hInv h k hp 0 1 (by norm_num [pfaffianSection_discriminant])
    30 2 (by simp) (by
      rw [pfaffianSection_discriminant,pfaffianSection_discriminant]
      simp only [map_mul,map_add,map_pow,map_ofNat,map_neg,map_zero,map_one]
      ring)
  omega

end SelmerRank.HigherSiegel
