import SelmerRank.MordellPolynomialRigidity
import Mathlib.NumberTheory.FLT.Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Polynomial

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

/-- A polynomial Mordell family with discriminant a sixth power has
only the weighted scaling of the constant solution. -/
theorem mordellPolynomial_weighted (P Q W : F[X]) (d : F) (hd : d≠0)
    (hW : W≠0) (h : P^3-Q^2=C d*W^6) :
    ∃ a b : F,P=C a*W^2 ∧ Q=C b*W^3 := by
  induction hn : W.natDegree using Nat.strong_induction_on generalizing P Q W with
  | h n ih =>
    by_cases hzero : n=0
    · have hdeg : W.natDegree=0 := hn.trans hzero
      have hC := eq_C_of_natDegree_eq_zero hdeg
      let w := W.coeff 0
      have hw : w≠0 := by
        intro hz
        apply hW
        rw [hC,show W.coeff 0=0 from hz,C_0]
      have he : P^3-Q^2=C (d*w^6) := by
        rw [h,hC,←C_pow,←C_mul]
      obtain ⟨hP,hQ⟩ := mordellPolynomial_constant P Q _ (mul_ne_zero hd (pow_ne_zero _ hw)) he
      refine ⟨P.coeff 0/w^2,Q.coeff 0/w^3,?_,?_⟩
      · rw [hP,hC,←C_pow,←C_mul,div_mul_cancel₀ _ (pow_ne_zero _ hw),coeff_C_zero]
      · rw [hQ,hC,←C_pow,←C_mul,div_mul_cancel₀ _ (pow_ne_zero _ hw),coeff_C_zero]
    · have hpos : 0<W.natDegree := by omega
      by_cases hcop : IsCoprime W P
      · have hP : P≠0 := by
          intro hz
          exact hzero (hn ▸ natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd (hz ▸ dvd_zero W)))
        have hQ : Q≠0 := by
          intro hz
          have he := h
          rw [hz,zero_pow (by decide:2≠0),sub_zero] at he
          have hdvd : W ∣ P^3 := ⟨C d*W^5,by rw [he]; ring⟩
          exact hzero (hn ▸ natDegree_eq_zero_of_isUnit (hcop.pow_right.isUnit_of_dvd hdvd))
        have he : C (-d)*W^6+C (1:F)*P^3+C (-1:F)*Q^2=0 := by
          rw [C_neg,C_1,C_neg,C_1]
          linear_combination h
        have hh := Polynomial.flt_catalan (p:=6) (q:=3) (r:=2)
          (by decide) (by decide) (by decide) (by decide)
          (by norm_num) (by norm_num) (by norm_num)
          hW hP hQ hcop (neg_ne_zero.mpr hd) one_ne_zero (by norm_num) he
        exact (hzero (hn ▸ hh.1)).elim
      · have hc : ∃ z : F[X],z ∈ nonunits (F[X]) ∧ z≠0 ∧ z∣W ∧ z∣P := by
          by_contra! hc
          exact hcop (isCoprime_of_dvd W P (fun hz=>hW hz.1) hc)
        obtain ⟨z,hz,hz0,hzW,hzP⟩ := hc
        obtain ⟨r,hr,hrz⟩ := WfDvdMonoid.exists_irreducible_factor hz hz0
        obtain ⟨W₁,hW₁⟩ := hrz.trans hzW
        obtain ⟨P₁,hP₁⟩ := hrz.trans hzP
        have hq : r∣Q := by
          apply hr.prime.dvd_of_dvd_pow (n:=2)
          refine ⟨r^2*P₁^3-C d*r^5*W₁^6,?_⟩
          rw [hW₁,hP₁] at h
          linear_combination -h
        obtain ⟨Q₁,hQ₁⟩ := hq
        have he : r*P₁^3-Q₁^2=C d*r^4*W₁^6 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne_zero)
          rw [hW₁,hP₁,hQ₁] at h
          linear_combination h
        have hq' : r∣Q₁ := by
          apply hr.prime.dvd_of_dvd_pow (n:=2)
          refine ⟨P₁^3-C d*r^3*W₁^6,?_⟩
          linear_combination -he
        obtain ⟨Q₂,hQ₂⟩ := hq'
        have hp' : r∣P₁ := by
          apply hr.prime.dvd_of_dvd_pow (n:=3)
          refine ⟨Q₂^2+C d*r^2*W₁^6,?_⟩
          apply mul_left_cancel₀ hr.ne_zero
          rw [hQ₂] at he
          linear_combination he
        obtain ⟨P₂,hP₂⟩ := hp'
        have hq'' : r∣Q₂ := by
          apply hr.prime.dvd_of_dvd_pow (n:=2)
          refine ⟨r*(P₂^3-C d*W₁^6),?_⟩
          apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne_zero)
          rw [hP₂,hQ₂] at he
          linear_combination -he
        obtain ⟨Q₃,hQ₃⟩ := hq''
        have hnew : P₂^3-Q₃^2=C d*W₁^6 := by
          apply mul_left_cancel₀ (pow_ne_zero 6 hr.ne_zero)
          rw [hW₁,hP₁,hP₂,hQ₁,hQ₂,hQ₃] at h
          linear_combination h
        have hW₁₀ : W₁≠0 := fun hz=>hW (by rw [hW₁,hz,mul_zero])
        have hlt : W₁.natDegree<n := by
          have hdg : W.natDegree=r.natDegree+W₁.natDegree := by rw [hW₁,natDegree_mul hr.ne_zero hW₁₀]
          have hrpos := hr.natDegree_pos
          omega
        obtain ⟨a,b,ha,hb⟩ := ih W₁.natDegree hlt P₂ Q₃ W₁ hW₁₀ hnew rfl
        refine ⟨a,b,?_,?_⟩
        · rw [hW₁,hP₁,hP₂,ha]
          ring
        · rw [hW₁,hQ₁,hQ₂,hQ₃,hb]
          ring

theorem mordellPolynomial_relative_evaluation (P Q χ : F[X]) (d : F) (hd : d≠0)
    (hχ : eval 0 χ=1) (hχne : χ≠0) (h : P^3-Q^2=C d*(χ^2)^6) :
    eval 1 P=(eval 1 χ)^4*eval 0 P ∧ eval 1 Q=(eval 1 χ)^6*eval 0 Q := by
  obtain ⟨a,b,ha,hb⟩ := mordellPolynomial_weighted P Q (χ^2) d hd (pow_ne_zero _ hχne) h
  constructor
  · rw [ha,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_pow,eval_pow,hχ]
    ring
  · rw [hb,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_pow,eval_pow,hχ]
    ring

end SelmerRank
