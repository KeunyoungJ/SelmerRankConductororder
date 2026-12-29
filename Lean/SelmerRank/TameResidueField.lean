import SelmerRank.ResidueTwoTorsion

set_option autoImplicit false
noncomputable section
open IsDedekindDomain HeightOneSpectrum WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem localResidueIdeal_one (v : FinitePrime K) :
    localResidueIdeal v 1 = IsLocalRing.maximalIdeal (LocalIntegers v) := by
  ext a
  rw [← not_iff_not,IsLocalRing.notMem_maximalIdeal,adicCompletionIntegers.isUnit_iff_valued_eq_one,
    mem_localResidueIdeal]
  change ¬ localValuation v (a:LocalField v) ≤ residueThreshold 1 ↔ localValuation v (a:LocalField v) = 1
  by_cases h : a = 0
  · simp [h,residueThreshold]
  · rw [localNatOrder_val v _ h,residueThreshold,residueThreshold,← WithZero.exp_zero,
      WithZero.exp_le_exp,WithZero.exp_injective.eq_iff]
    omega

def localResidueFieldEquiv (v : FinitePrime K) :
    (𝓞 K ⧸ v.asIdeal) ≃+* LocalResidue v :=
  (Ideal.quotEquivOfEq (pow_one v.asIdeal).symm).trans
    ((localResidueQuotientEquiv v 1).trans (Ideal.quotEquivOfEq (localResidueIdeal_one v)))

theorem localResidueField_card (v : FinitePrime K) :
    Nat.card (LocalResidue v) = v.asIdeal.absNorm := by
  rw [← Nat.card_congr (localResidueFieldEquiv v).toEquiv,
    ← pow_one v.asIdeal,primePowerQuotient_card,pow_one]
  rw [pow_one]

instance localResidueField_finite (v : FinitePrime K) : Finite (LocalResidue v) := by
  apply Nat.finite_of_card_ne_zero
  rw [localResidueField_card]
  have h := primeNorm_pos v
  unfold primeNorm at h
  exact ne_of_gt (by exact_mod_cast h)

theorem tameResidue_two_ne_zero (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    (2 : LocalResidue v) ≠ 0 := by
  intro h
  have h' := (residue_nat_eq_zero_iff v 2).mp h
  exact hv (show (6:𝓞 K) ∈ v.asIdeal from by rw [show (6:𝓞 K) = 3*2 by norm_num]; exact v.asIdeal.mul_mem_left _ h')

theorem tameResidue_three_ne_zero (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    (3 : LocalResidue v) ≠ 0 := by
  intro h
  have h' := (residue_nat_eq_zero_iff v 3).mp h
  exact hv (show (6:𝓞 K) ∈ v.asIdeal from by rw [show (6:𝓞 K) = 2*3 by norm_num]; exact v.asIdeal.mul_mem_left _ h')

theorem tameResidue_exists_nonsquare (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    ∃ a : LocalResidue v, a ≠ 0 ∧ ¬ ∃ y : LocalResidue v, y^2 = a := by
  let F := LocalResidue v
  let f : Fˣ → Fˣ := fun x => x^2
  have hne : (-1:Fˣ) ≠ 1 := by
    intro he
    have hh := congrArg (fun x : Fˣ => (x:F)) he
    change -(1:F) = 1 at hh
    exact tameResidue_two_ne_zero v hv (by linear_combination -hh)
  have hns : ¬ Function.Injective f := fun h => hne (h (by simp [f]))
  have hnot : ¬ Function.Surjective f := fun h => hns (Finite.injective_iff_surjective.mpr h)
  obtain ⟨a,ha⟩ := not_forall.mp hnot
  refine ⟨a,a.ne_zero,?_⟩
  rintro ⟨y,hy⟩
  have hy0 : y ≠ 0 := fun hh => a.ne_zero (by rw [← hy,hh,zero_pow (by decide : 2 ≠ 0)])
  exact ha ⟨Units.mk0 y hy0,Units.ext hy⟩

end SelmerRank
