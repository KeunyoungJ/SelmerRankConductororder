import SelmerRank.QuarticPlaceContentPrecision
import SelmerRank.QuarticLowDiscSolubility

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open NumberField Filter
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cofinite_natBound {ι : Type} (f : ι→ℕ)
    (h : ∀ᶠ i in cofinite,f i=0) : ∃ M : ℕ,∀ i,f i≤M := by
  let S := (eventually_cofinite.mp h).toFinset
  refine ⟨S.sup f,fun i=>?_⟩
  by_cases hi : i∈S
  · exact Finset.le_sup (f:=f) hi
  · have hzero : f i=0 := by
      by_contra hn
      exact hi ((eventually_cofinite.mp h).mem_toFinset.mpr hn)
    rw [hzero]
    exact Nat.zero_le _

theorem localNatOrder_natCast_cofinite (n : ℕ) (hn : n≠0) :
    ∀ᶠ v : FinitePrime K in cofinite,localNatOrder v (n:LocalIntegers v)=0 := by
  filter_upwards [coeffOrder_cofinite (n:K)] with v hv
  have he := localNatOrder_val v (n:LocalIntegers v) (localNatCast_ne_zero v hn)
  have hval : localValuation v (n:LocalField v)=1 := by
    rw [←map_natCast (algebraMap K (LocalField v)) n,
      localValuation_algebraMap_exp v (by exact_mod_cast hn),hv,neg_zero,WithZero.exp_zero]
  change localValuation v ((LocalIntegers v).subtype (n:LocalIntegers v))=_ at he
  rw [map_natCast,hval,residueThreshold,←WithZero.exp_zero,WithZero.exp_injective.eq_iff] at he
  omega

theorem quarticPlaceWeight_uniform_precision (a : IntegralContent K) :
    ∃ C : ℕ,0<C∧ ∀ (v : FinitePrime K) (f h : BinaryQuartic (LocalField v))
      (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (_hd : f.discInvariant≠0) (j : ℕ),
      C*(1+localNatOrder v (f.integralLift v hf).discInvariant)≤j→
      f.LocalCongruent v h j→h.discInvariant≠0 ∧
        localNatOrder v (h.integralLift v hh).discInvariant=localNatOrder v (f.integralLift v hf).discInvariant ∧
        quarticPlaceWeight v (contentAt a v) f=quarticPlaceWeight v (contentAt a v) h := by
  obtain ⟨M,hM⟩ := cofinite_natBound (fun v=>(contentAt a v).toNat) ((contentAt_cofinite a).mono fun v hv=>by simp [hv])
  obtain ⟨D,hD⟩ := cofinite_natBound (fun v : FinitePrime K=>localNatOrder v 48) (localNatOrder_natCast_cofinite (K:=K) 48 (by decide))
  obtain ⟨E,hE⟩ := cofinite_natBound (fun v : FinitePrime K=>localNatOrder v 1728) (localNatOrder_natCast_cofinite (K:=K) 1728 (by decide))
  obtain ⟨S,hS,hsol⟩ := quarticLocalSoluble_uniform_precision K
  let C := max S (max 2 (6*(M+1)+D+E))
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro v f h hf hh hd j hj he
  let ν := localNatOrder v (f.integralLift v hf).discInvariant
  change C*(1+ν)≤j at hj
  have hC₂ : 2≤C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₁ : C≤j := by nlinarith
  have hJ : 2*ν+1≤j := by
    have h := Nat.mul_le_mul_right (1+ν) hC₂
    omega
  obtain ⟨hdh,hν,hcos,_⟩ := admissibleQuarticCosets_eq_of_congruent v f h hf hh hd j hJ he
  have hS' : S*(1+ν)≤j := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hj
  have hsol' := hsol v f h hf hh hd j hS' he
  let c := (contentAt a v).toNat
  have hc : (c:ℤ)=contentAt a v := Int.toNat_of_nonneg (contentAt_nonneg a v)
  have hB' : 6*(M+1)+D+E≤C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA : 6*(c+1)+localNatOrder v 48≤j := by
    have hm := hM v
    have hd := hD v
    omega
  have hB : 6*(c+1)+localNatOrder v 1728≤j := by
    have hm := hM v
    have he := hE v
    omega
  have hcon := quarticPlaceContent_congruent v c f h hf hh hd hdh j hA hB he
  rw [hc] at hcon
  refine ⟨hdh,hν,?_⟩
  unfold quarticPlaceWeight
  simp only [hf,hh,true_and]
  have hp : (localValuation v f.normalizedA≤1 ∧ localValuation v f.normalizedB≤1 ∧
      quarticPlaceContent v f=contentAt a v ∧ quarticLocalSoluble f) ↔
      (localValuation v h.normalizedA≤1 ∧ localValuation v h.normalizedB≤1 ∧
      quarticPlaceContent v h=contentAt a v ∧ quarticLocalSoluble h) := by
    simpa only [and_assoc] using and_congr hcon hsol'
  by_cases hp₁ : localValuation v f.normalizedA≤1 ∧ localValuation v f.normalizedB≤1 ∧
      quarticPlaceContent v f=contentAt a v ∧ quarticLocalSoluble f
  · rw [ite_eq_left hp₁,ite_eq_left (hp.mp hp₁),localQuarticAdmissible_card,localQuarticAdmissible_card,hcos]
  · rw [ite_eq_right hp₁,ite_eq_right (fun h=>hp₁ (hp.mpr h))]

end SelmerRank
