import SelmerRank.LocalPolynomialSmooth
import SelmerRank.TameResidueField

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Polynomial IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def smoothPolynomialRegion (P : (LocalIntegers v)[X]) (j : ℕ) :
    Set (LocalIntegers v) :=
  {x | localValuation v (↑(P.eval x) : LocalField v) ≤ residueThreshold j ∧
    localValuation v (↑(P.derivative.eval x) : LocalField v) = 1}

theorem residue_ne_zero_of_val_one (x : LocalIntegers v)
    (h : localValuation v (x:LocalField v) = 1) :
    IsLocalRing.residue (LocalIntegers v) x ≠ 0 := by
  rw [ne_eq,IsLocalRing.residue_eq_zero_iff,IsLocalRing.notMem_maximalIdeal]
  exact (adicCompletionIntegers.isUnit_iff_valued_eq_one).mpr h

theorem polynomial_smooth_total_mass (P : (LocalIntegers v)[X]) (j D : ℕ)
    (hj : 0 < j) (hD : P.natDegree ≤ D) :
    (localHaar v).real (smoothPolynomialRegion v P j) ≤ D/primeNorm v^j := by
  let R := P.map (IsLocalRing.residue (LocalIntegers v))
  let S := smoothPolynomialRegion v P j
  by_cases hS : S.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hS
    have hR : R ≠ 0 := by
      intro he
      have hne := residue_ne_zero_of_val_one v (P.derivative.eval x₀) hx₀.2
      apply hne
      have h := congrArg (fun Q : (LocalResidue v)[X] =>
        Q.derivative.eval (IsLocalRing.residue (LocalIntegers v) x₀)) he
      simpa [R,derivative_map] using h
    let A := (Set.toFinite (IsLocalRing.residue (LocalIntegers v) '' S)).toFinset
    have hA : A ⊆ R.roots.toFinset := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := (Set.toFinite _).mem_toFinset.mp ha
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hR,show R =
        P.map (IsLocalRing.residue (LocalIntegers v)) from rfl,Polynomial.IsRoot.def,eval_map_apply]
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      rw [← localResidueIdeal_one,mem_localResidueIdeal]
      exact hx.1.trans (residueThreshold_antitone hj)
    have hcount : A.card ≤ D := (Finset.card_le_card hA).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (Polynomial.natDegree_map_le.trans hD)))
    have hex (a : A) : ∃ x : LocalIntegers v, x ∈ S ∧
        IsLocalRing.residue (LocalIntegers v) x = a.val :=
      (Set.toFinite _).mem_toFinset.mp a.property
    choose x hx hres using hex
    let T := fun a : A => {y : LocalIntegers v |
      localValuation v ((y:LocalField v)-x a) ≤ residueThreshold 1 ∧
      localValuation v (↑(P.eval y) : LocalField v) ≤ residueThreshold j}
    have hsub : S ⊆ ⋃ a : A, T a := by
      intro y hy
      let a : A := ⟨IsLocalRing.residue (LocalIntegers v) y,
        (Set.toFinite _).mem_toFinset.mpr ⟨y,hy,rfl⟩⟩
      apply mem_iUnion.mpr
      refine ⟨a,?_,hy.1⟩
      change y-x a ∈ localResidueIdeal v 1
      rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero,hres]
    have hT (a : A) : (localHaar v).real (T a) = 1/primeNorm v^j :=
      polynomial_smooth_mass v P (x a) ((hx a).1.trans (residueThreshold_antitone hj)) (hx a).2 j hj
    calc
      _ ≤ (localHaar v).real (⋃ a : A, T a) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ a : A, (localHaar v).real (T a) := measureReal_iUnion_fintype_le _
      _ = A.card/primeNorm v^j := by
        simp only [hT,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,div_eq_mul_inv,one_mul]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg (primeNorm_pos v).le _)
  · rw [show smoothPolynomialRegion v P j = ∅ from Set.not_nonempty_iff_eq_empty.mp hS,
      measureReal_empty]
    exact div_nonneg (by positivity) (pow_nonneg (primeNorm_pos v).le _)

end SelmerRank
