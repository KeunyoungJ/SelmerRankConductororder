import SelmerRank.RecordLatticeError
import SelmerRank.IdealMultiplicityCounts

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Filter NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Include the entire fixed prime set, even where the recorded
valuation is zero. Every other recorded prime has positive valuation. -/
def recordPrecisionOrder (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ)
    (v : FinitePrime K) : ℕ :=
  if v∈S ∪ idealPrimeSupport I then c*(1+idealPrimeMultiplicity I v) else 0

theorem recordPrecisionOrder_cofinite (S : Finset (FinitePrime K))
    (I : NonzeroIntegralIdeal K) (c : ℕ) :
    ∀ᶠ v in cofinite,recordPrecisionOrder S I c v=0 := by
  apply eventually_cofinite.mpr
  apply (S∪idealPrimeSupport I).finite_toSet.subset
  intro v hv
  by_contra h
  exact hv (by simp [recordPrecisionOrder,show v∉S∪idealPrimeSupport I from h])

def recordModulus (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ) :
    NonzeroIntegralIdeal K :=
  ⟨idealOfOrders (recordPrecisionOrder S I c),
    idealOfOrders_nonzero _ (recordPrecisionOrder_cofinite S I c)⟩

def recordModulusConstant (S : Finset (FinitePrime K)) (c : ℕ) : ℕ :=
  ∏ v∈S,v.asIdeal.absNorm^c

theorem recordModulus_norm_le (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ) :
    (recordModulus S I c).val.absNorm≤recordModulusConstant S c*I.val.absNorm^(2*c) := by
  let T := S∪idealPrimeSupport I
  have hfin : ∀ v∉T,recordPrecisionOrder S I c v=0 := by
    intro v hv
    unfold recordPrecisionOrder
    exact ite_eq_right hv
  have he : ((recordModulus S I c).val.absNorm:ℝ)=
      ∏ v∈T,primeNorm v^(recordPrecisionOrder S I c v) := by
    change ((idealOfOrders (recordPrecisionOrder S I c)).absNorm:ℝ)=_
    rw [idealOfOrders_eq_prod _ T hfin]
    simp [map_prod,map_pow,primeNorm]
  have hconst : (recordModulusConstant S c:ℝ)=
      ∏ v∈T,primeNorm v^(if v∈S then c else 0) := by
    unfold recordModulusConstant
    rw [Nat.cast_prod]
    simp_rw [Nat.cast_pow]
    change (∏ v∈S,primeNorm v^c)=_
    rw [←Finset.prod_subset (show S⊆T from Finset.subset_union_left) (f:=fun v=>primeNorm v^(if v∈S then c else 0))]
    · apply Finset.prod_congr rfl
      intro v hv
      simp [hv]
    · intro v _ hv
      simp [hv]
  have hnorm : (I.val.absNorm:ℝ)^(2*c)=
      ∏ v∈T,primeNorm v^(2*c*idealPrimeMultiplicity I v) := by
    rw [idealNorm_prod,←Finset.prod_pow]
    rw [←Finset.prod_subset (show idealPrimeSupport I⊆T from Finset.subset_union_right)
      (f:=fun v=>primeNorm v^(2*c*idealPrimeMultiplicity I v))]
    · apply Finset.prod_congr rfl
      intro v _
      rw [←pow_mul,Nat.mul_comm (idealPrimeMultiplicity I v)]
    · intro v _ hv
      have hz := not_not.mp (fun h=>hv ((mem_idealPrimeSupport I v).mpr h))
      simp [hz]
  have hh : ((recordModulus S I c).val.absNorm:ℝ)≤(recordModulusConstant S c:ℝ)*(I.val.absNorm:ℝ)^(2*c) := by
    rw [he,hconst,hnorm,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun v _=>pow_nonneg (primeNorm_pos v).le _)
    intro v hv
    rw [←pow_add]
    apply pow_le_pow_right₀ (primeNorm_one_le v)
    rw [recordPrecisionOrder,ite_eq_left hv]
    by_cases hs : v∈S
    · rw [ite_eq_left hs]
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
      omega
    · rw [ite_eq_right hs]
      have hm : 1 ≤ idealPrimeMultiplicity I v := Nat.pos_of_ne_zero
        ((mem_idealPrimeSupport I v).mp ((Finset.mem_union.mp hv).resolve_left hs))
      have hd : 1+idealPrimeMultiplicity I v ≤ 2*idealPrimeMultiplicity I v := by omega
      rw [zero_add,show 2*c*idealPrimeMultiplicity I v=c*(2*idealPrimeMultiplicity I v) by ring]
      exact Nat.mul_le_mul_left c hd
  exact_mod_cast hh

/-- A single fixed precision exponent at every selected place supplies
the actual modulus condition of the truncated weighted lattice sum. -/
theorem actualRecordLatticeError_saving (S : Finset (FinitePrime K)) (d c : ℕ) (α κ a : ℝ)
    (ha : 0<a) (hκ : 0<κ) (hsmall : a*(2*c*d+3:ℕ)<κ/2) :
    ∃ C : ℝ,0≤C ∧ ∀ (Z B : ℝ),1≤Z → 0≤B →
      ∀ (T : Finset (NonzeroIntegralIdeal K)), (∀ I∈T,(I.val.absNorm:ℝ)≤Z^a) →
      ∀ (w e : ∀ I,RecordResidues I (fun _=>recordModulus S I c) d→ℝ),
      (∀ I∈T,∀ z,|w I z|≤1) → (∀ I∈T,∀ z,|e I z|≤B*Z^(α-κ)) →
      |∑ I∈T,recordWeightedError d I (fun _=>recordModulus S I c) (w I) (e I)|≤
        C*B*Z^(α-κ/2) := by
  obtain ⟨C,hC,h⟩ := recordWeightedError_saving (K:=K) d (2*c) (recordModulusConstant S c) α κ a ha hκ hsmall
  refine ⟨C,hC,?_⟩
  intro Z B hZ hB T hT w e hw he
  exact h Z B hZ hB (fun I _=>recordModulus S I c) (fun I _=>recordModulus_norm_le S I c) T hT w e hw he

end SelmerRank
