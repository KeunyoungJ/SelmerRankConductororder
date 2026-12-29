import SelmerRank.OddTorsionHeight

set_option autoImplicit false
noncomputable section
open NumberField Polynomial
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def oddTorsionDenominator (m : ℕ) : ℕ := if m=3 then 3 else 5

theorem oddTorsionDenominator_pos (m : ℕ) : 0 < oddTorsionDenominator m := by
  unfold oddTorsionDenominator
  split <;> decide

theorem oddTorsion_scaled_root_integral (m : ℕ) (A B : 𝓞 K) (x : K)
    (h : oddTorsionForm m (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B) x = 0) :
    (oddTorsionDenominator m:K)*x ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) := by
  let g := oddTorsionForm m (C A) (C B) (X:(𝓞 K)[X])
  have he : aeval x g = 0 := by
    unfold g
    unfold oddTorsionForm at h ⊢
    split at h <;> simp_all only [ite_true,ite_false]
    all_goals simpa only [torsionF3,torsionF5,torsionF2,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_C,aeval_X] using h
  have hl : g.leadingCoeff = (oddTorsionDenominator m:𝓞 K) := by
    unfold g oddTorsionForm oddTorsionDenominator
    split
    · exact (torsionF3_leading A B).2
    · exact (torsionF5_leading A B).2
  have hi := isIntegral_leadingCoeff_smul g x he
  rw [hl,Algebra.smul_def,map_natCast] at hi
  obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mp hi
  exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y,by simp,hy⟩

theorem oddTorsion_B_fiber_le (m : ℕ) (A x : K) (hA : A ≠ 0) (T : Finset K)
    (hT : ∀ B ∈ T, oddTorsionForm m A B x = 0) : T.card ≤ 4 := by
  by_cases hm : m=3
  · have hx : T.Nonempty → x ≠ 0 := by
      rintro ⟨B,hB⟩ rfl
      have h := hT B hB
      simp [oddTorsionForm,hm,torsionF3] at h
      exact hA h
    by_cases hne : T.Nonempty
    · have hf : ∀ B ∈ T, ∀ B' ∈ T, B=B' := by
        intro B hB B' hB'
        have h₁ := hT B hB
        have h₂ := hT B' hB'
        simp only [oddTorsionForm,hm,ite_true,torsionF3] at h₁ h₂
        have hh : (12*x)*(B-B')=0 := by linear_combination h₁-h₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (hx hne)))
      exact (Finset.card_le_one.mpr hf).trans (by decide)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  · let g := torsionF5 (C A) (X:K[X]) (C x)
    have hg := torsionF5_B_leading A x
    have hzero : g ≠ 0 := by intro he; have := hg.2; change g.leadingCoeff = _ at this; rw [he,leadingCoeff_zero] at this; norm_num at this
    have hsub : T ⊆ g.roots.toFinset := by
      intro B hB
      rw [Multiset.mem_toFinset,mem_roots hzero]
      have he := hT B hB
      unfold g
      simpa only [IsRoot.def,torsionF5,torsionF3,torsionF2,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_natCast,eval_ofNat,oddTorsionForm,hm,ite_false] using he
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans_eq hg.1))

end SelmerRank
