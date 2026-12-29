import SelmerRank.HigherLowRationalRank
import Mathlib.FieldTheory.Perfect

/-! Over a finite field a nonrational double root of a binary
quartic forces it to be a scalar multiple of a square. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Polynomial Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Finite k]
local notation "L" => AlgebraicClosure k
local notation "ι" => algebraMap k L

theorem low_double_minpoly (f : k[X]) (t : L) (h : aeval t f = 0)
    (h' : aeval t f.derivative = 0) :
    minpoly k t ^ 2 ∣ f := by
  obtain ⟨g,hg⟩ := minpoly.dvd k t h
  have hc : IsCoprime (minpoly k t) (minpoly k t).derivative :=
    (Polynomial.separable_def _).mp (Algebra.IsSeparable.isSeparable k t)
  have hd := minpoly.dvd k t h'
  rw [hg,derivative_mul] at hd
  have h₀ : minpoly k t ∣ (minpoly k t).derivative * g := (dvd_add_left (dvd_mul_right (minpoly k t) g.derivative)).mp hd
  obtain ⟨r,hr⟩ := hc.dvd_of_dvd_mul_left h₀
  exact ⟨r,by rw [hg,hr,pow_two,mul_assoc]⟩

theorem low_nonrational_square (f : BinaryQuartic k) (t : L)
    (ht : t ∉ Set.range ι)
    (h : (f.map ι).affinePolynomial.eval t = 0)
    (h' : (f.map ι).affinePolynomial.derivative.eval t = 0) :
    ∃ a b c α : k, f = (squareQuadraticQuartic a b c).scaleCoeffs α := by
  have he : (f.map ι).affinePolynomial = f.affinePolynomial.map ι := by
    simp [BinaryQuartic.affinePolynomial,BinaryQuartic.map]
  rw [he,eval_map] at h
  rw [he,derivative_map,eval_map] at h'
  obtain ⟨g,hg⟩ := low_double_minpoly f.affinePolynomial t (by rw [aeval_def]; exact h)
    (by rw [aeval_def]; exact h')
  by_cases hf : f.affinePolynomial = 0
  · refine ⟨0,0,0,0,?_⟩
    have h₀ : f.a₀ = 0 := by simpa [BinaryQuartic.affinePolynomial,coeff_C_mul,coeff_X_pow] using congrArg (fun p => p.coeff 4) hf
    have h₁ : f.a₁ = 0 := by simpa [BinaryQuartic.affinePolynomial,coeff_C_mul,coeff_X_pow] using congrArg (fun p => p.coeff 3) hf
    have h₂ : f.a₂ = 0 := by simpa [BinaryQuartic.affinePolynomial,coeff_C_mul,coeff_X_pow] using congrArg (fun p => p.coeff 2) hf
    have h₃ : f.a₃ = 0 := by simpa [BinaryQuartic.affinePolynomial,coeff_C_mul,coeff_X_pow] using congrArg (fun p => p.coeff 1) hf
    have h₄ : f.a₄ = 0 := by simpa [BinaryQuartic.affinePolynomial,coeff_C_mul,coeff_X_pow] using congrArg (fun p => p.coeff 0) hf
    cases f
    simp_all [BinaryQuartic.scaleCoeffs]
  have hn : g ≠ 0 := fun h => hf (by rw [hg,h,mul_zero])
  have hd := f.affinePolynomial_degree_le
  have hi := Algebra.IsIntegral.isIntegral (R:=k) t
  have hm := minpoly.ne_zero hi
  rw [hg,natDegree_mul (pow_ne_zero _ hm) hn,natDegree_pow] at hd
  have h₂ := (minpoly.two_le_natDegree_iff hi).mpr ht
  have h₃ : (minpoly k t).natDegree = 2 := by omega
  have h₄ : g.natDegree = 0 := by omega
  let b := (minpoly k t).coeff 1
  let c := (minpoly k t).coeff 0
  have hm' : minpoly k t = X^2+C b*X+C c := by
    apply Polynomial.ext
    intro i
    rcases i with _|_|_|i
    · simp [c]
    · simp [b]
    · have h₅ := (minpoly.monic hi).coeff_natDegree
      rw [h₃] at h₅
      simp [h₅]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h₃]; omega)]
      simp [coeff_X_pow]
  refine ⟨1,b,c,g.coeff 0,?_⟩
  rw [hm',eq_C_of_natDegree_eq_zero h₄] at hg
  let q := (squareQuadraticQuartic 1 b c).scaleCoeffs (g.coeff 0)
  have he' : f.affinePolynomial = q.affinePolynomial := by
    rw [hg]
    simp only [q,BinaryQuartic.affinePolynomial,BinaryQuartic.scaleCoeffs,squareQuadraticQuartic,map_add,map_mul,map_pow,map_one,map_ofNat]
    ring
  apply (Function.LeftInverse.injective (f:=BinaryQuartic.coeffs) (g:=BinaryQuartic.ofCoeffs)
    BinaryQuartic.ofCoeffs_coeffs)
  change f.coeffs = q.coeffs
  funext i
  have hi := congrArg (fun p => p.coeff (4-i.val)) he'
  fin_cases i <;> simpa [BinaryQuartic.affinePolynomial,BinaryQuartic.coeffs,coeff_C_mul,coeff_X_pow] using hi

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "r" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem low_residue_square (f : BinaryQuartic O)
    (h : ∃ a b c α : r, f.map φ = (squareQuadraticQuartic a b c).scaleCoeffs α) :
    f.discInvariant ∈ localResidueIdeal v 2 := by
  obtain ⟨a,b,c,α,h⟩ := h
  obtain ⟨a',ha⟩ := IsLocalRing.residue_surjective (R:=O) a
  obtain ⟨b',hb⟩ := IsLocalRing.residue_surjective (R:=O) b
  obtain ⟨c',hc⟩ := IsLocalRing.residue_surjective (R:=O) c
  obtain ⟨α',hα⟩ := IsLocalRing.residue_surjective (R:=O) α
  apply square_congruent_disc v _ a' b' c' α'
  intro i
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero]
  have he : (f.map φ).coeffs i = ((squareQuadraticQuartic a b c).scaleCoeffs α).coeffs i :=
    congrFun (congrArg BinaryQuartic.coeffs h) i
  rw [←ha,←hb,←hc,←hα] at he
  fin_cases i <;> simp [BinaryQuartic.map,BinaryQuartic.coeffs,BinaryQuartic.scaleCoeffs,
    squareQuadraticQuartic,map_ofNat] at he ⊢ <;> exact he

theorem low_rank_geometric (h₂ : (2:r) ≠ 0) (h₃ : (3:r) ≠ 0)
    (Q P : Matrix (Fin 4) (Fin 4) O)
    (h : (quadricResolventQuartic Q P).discInvariant ∉ localResidueIdeal v 2)
    (t : AlgebraicClosure r) :
    3 ≤ (t • (Q.map φ).map (algebraMap r (AlgebraicClosure r)) +
      (P.map φ).map (algebraMap r (AlgebraicClosure r))).rank := by
  let j := algebraMap r (AlgebraicClosure r)
  by_contra! hr
  apply h
  by_cases ht : t ∈ Set.range j
  · obtain ⟨a,rfl⟩ := ht
    apply low_rank_rational v h₂ h₃ Q P a
    have he := rank_map_lower j (a • Q.map φ + P.map φ)
    have hmap : (a • Q.map φ + P.map φ).map j = j a • (Q.map φ).map j + (P.map φ).map j := by
      ext i l
      simp [Matrix.add_apply,Matrix.smul_apply]
    rw [hmap] at he
    exact he.trans (Nat.le_of_lt_succ hr)
  have hf := low_rank_affine (show (2:AlgebraicClosure r) ≠ 0 by simpa [map_ofNat] using (map_ne_zero j).mpr h₂)
    (show (3:AlgebraicClosure r) ≠ 0 by simpa [map_ofNat] using (map_ne_zero j).mpr h₃)
    ((Q.map φ).map j) ((P.map φ).map j) t (Nat.le_of_lt_succ hr)
  rw [←quadricResolventQuartic_map,←quadricResolventQuartic_map] at hf
  exact low_residue_square v _ (low_nonrational_square _ t ht hf.1 hf.2)

theorem low_rank_pencil (h₂ : (2:r) ≠ 0) (h₃ : (3:r) ≠ 0)
    (Q P : Matrix (Fin 4) (Fin 4) O) (h : (quadricResolventQuartic Q P).discInvariant ∉ localResidueIdeal v 2)
    (x y : AlgebraicClosure r) (hxy : x ≠ 0 ∨ y ≠ 0) :
    3 ≤ (x • (Q.map φ).map (algebraMap r (AlgebraicClosure r)) +
      y • (P.map φ).map (algebraMap r (AlgebraicClosure r))).rank := by
  by_cases hy : y = 0
  · have hx := hxy.resolve_right (not_not.mpr hy)
    have he : 3 ≤ (Q.map φ).rank := by
      by_contra! hu
      exact h (low_rank_disc v h₂ h₃ Q P (Nat.le_of_lt_succ hu))
    rw [hy,zero_smul,add_zero,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hx)]
    exact he.trans (rank_map_lower _ _)
  · rw [show x • (Q.map φ).map (algebraMap r (AlgebraicClosure r)) +
      y • (P.map φ).map (algebraMap r (AlgebraicClosure r)) =
      y • ((x/y) • (Q.map φ).map (algebraMap r (AlgebraicClosure r)) +
        (P.map φ).map (algebraMap r (AlgebraicClosure r))) by
          rw [smul_add,smul_smul,mul_div_cancel₀ _ hy],
      rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hy)]
    exact low_rank_geometric v h₂ h₃ Q P h _

end SelmerRank.HigherRecord
