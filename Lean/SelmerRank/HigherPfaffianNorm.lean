import SelmerRank.HigherPfaffianPoints

/-! Norms of the linear forms on the degree-five section. The
nonconstant term in the odd coordinate has degree at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def pfaffianNorm (A B C₁ a b c d e : F) : F[X] :=
  (C a+C b*X+C d*X^2)^2-(C c+C e*X)^2*(X^3+C A*X^2+C B*X+C C₁)

theorem pfaffian_norm_coeff (A B C₁ a b c d e : F) :
    let f := pfaffianNorm A B C₁ a b c d e
    f.coeff 0 = a^2-c^2*C₁ ∧ f.coeff 1 = 2*a*b-c^2*B-2*c*e*C₁ ∧
    f.coeff 2 = b^2+2*a*d-c^2*A-2*c*e*B-e^2*C₁ ∧
    f.coeff 3 = 2*b*d-c^2-2*c*e*A-e^2*B ∧ f.coeff 4 = d^2-2*c*e-e^2*A ∧
    f.coeff 5 = -e^2 ∧ f.natDegree ≤ 5 := by
  dsimp only
  rw [show pfaffianNorm A B C₁ a b c d e =
    C (a^2-c^2*C₁) + C (2*a*b-c^2*B-2*c*e*C₁)*X +
      C (b^2+2*a*d-c^2*A-2*c*e*B-e^2*C₁)*X^2 +
      C (2*b*d-c^2-2*c*e*A-e^2*B)*X^3 + C (d^2-2*c*e-e^2*A)*X^4 +
      C (-e^2)*X^5 by
    simp only [pfaffianNorm,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
    ring]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_C_zero,ite_true,ite_false,mul_zero,mul_one,zero_add,add_zero]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  split_ifs <;> first | omega | ring

theorem pfaffian_norm_root [IsAlgClosed F] (A B C₁ a b c d e x : F)
    (h : (pfaffianNorm A B C₁ a b c d e).eval x = 0) :
    ∃ y, y^2=x^3+A*x^2+B*x+C₁ ∧ a+b*x+d*x^2+(c+e*x)*y=0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+A*x^2+B*x+C₁) (by decide : 0 < 2)
  simp only [pfaffianNorm,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,←hy] at h
  rw [←mul_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with he | he
  · exact ⟨-y,by rw [neg_sq,hy],by rw [he]; ring⟩
  · exact ⟨y,hy,by rw [he]; ring⟩

theorem pfaffian_norm_monomial [IsAlgClosed F] (f : F[X]) (h : ∀ x, f.eval x = 0 → x = 0) :
    f = C f.leadingCoeff * X^f.natDegree := by
  have hr : f.roots = Multiset.replicate f.roots.card 0 :=
    Multiset.eq_replicate_card.mpr fun x hx => h x (isRoot_of_mem_roots hx)
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots,hr]
  simp [IsAlgClosed.card_roots_eq_natDegree]


theorem pfaffian_norm_flex [IsAlgClosed F] (A B C₁ a b c d e : F) (he : e ≠ 0)
    (h : ∀ x y, y^2=x^3+A*x^2+B*x+C₁ → a+b*x+d*x^2+(c+e*x)*y=0 → x=0) :
    a^2-c^2*C₁=0 ∧ 2*a*b-c^2*B-2*c*e*C₁=0 ∧
    b^2+2*a*d-c^2*A-2*c*e*B-e^2*C₁=0 ∧
    2*b*d-c^2-2*c*e*A-e^2*B=0 ∧ d^2-2*c*e-e^2*A=0 := by
  let f := pfaffianNorm A B C₁ a b c d e
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hd⟩ := pfaffian_norm_coeff A B C₁ a b c d e
  have hf : f = C f.leadingCoeff * X^f.natDegree := by
    apply pfaffian_norm_monomial
    intro x hx
    obtain ⟨y,hy,hl⟩ := pfaffian_norm_root A B C₁ a b c d e x hx
    exact h x y hy hl
  have hdeg : f.natDegree=5 := le_antisymm hd (le_natDegree_of_ne_zero (h₅.trans_ne (neg_ne_zero.mpr (pow_ne_zero _ he))))
  rw [hdeg] at hf
  have hz (i : ℕ) (hi : i < 5) : f.coeff i=0 := by rw [hf,coeff_C_mul_X_pow,ite_eq_right hi.ne]
  exact ⟨h₀.symm.trans (hz 0 (by decide)),h₁.symm.trans (hz 1 (by decide)),
    h₂.symm.trans (hz 2 (by decide)),h₃.symm.trans (hz 3 (by decide)),h₄.symm.trans (hz 4 (by decide))⟩

theorem pfaffian_norm_constant [IsAlgClosed F] (A B C₁ a b c d : F)
    (h : ∀ x y, y^2=x^3+A*x^2+B*x+C₁ → a+b*x+d*x^2+c*y ≠ 0) :
    a ≠ 0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let f := pfaffianNorm A B C₁ a b c d 0
  have hf (x : F) : f.eval x ≠ 0 := by
    intro hx
    obtain ⟨y,hy,hl⟩ := pfaffian_norm_root A B C₁ a b c d 0 x hx
    exact h x y hy (by simpa using hl)
  have hd : f.degree=0 := by
    by_contra hd
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f hd
    exact hf x hx
  have hz (i : ℕ) (hi : i ≠ 0) : f.coeff i=0 := by rw [eq_C_of_degree_eq_zero hd,coeff_C_of_ne_zero hi]
  obtain ⟨h₀,_,h₂,h₃,h₄,_,_⟩ := pfaffian_norm_coeff A B C₁ a b c d 0
  have he : d=0 := sq_eq_zero_iff.mp (by simpa using h₄.symm.trans (hz 4 (by decide)))
  subst d
  have hc : c=0 := sq_eq_zero_iff.mp (by simpa using h₃.symm.trans (hz 3 (by decide)))
  subst c
  have hb : b=0 := sq_eq_zero_iff.mp (by simpa using h₂.symm.trans (hz 2 (by decide)))
  subst b
  refine ⟨?_,rfl,rfl,rfl⟩
  intro ha
  apply hf 0
  rw [←coeff_zero_eq_eval_zero]
  simpa [f,ha] using h₀

end SelmerRank.HigherSiegel
