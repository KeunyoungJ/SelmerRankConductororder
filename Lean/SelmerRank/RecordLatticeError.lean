import SelmerRank.IntegralIdealNormCount
import SelmerRank.ResiduePacking
import SelmerRank.ArchLatticeError

/-! H pair-main/orbit-main. Count the actual residue vector indices and
signed subset terms before applying the uniform per-coset error. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem nonzeroIdeal_norm_pos (I : NonzeroIntegralIdeal K) : 0<I.val.absNorm :=
  Ideal.absNorm_pos_of_nonZeroDivisors ⟨I.val,mem_nonZeroDivisors_of_ne_zero I.property⟩

theorem idealSupport_pow_le_norm (I : NonzeroIntegralIdeal K) :
    (2:ℝ)^(idealPrimeSupport I).card≤I.val.absNorm := by
  rw [idealNorm_prod,←Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _=>by norm_num)
  intro v hv
  have h := Nat.pos_of_ne_zero ((mem_idealPrimeSupport I v).mp hv)
  exact (primeNorm_two_le v).trans (le_self_pow₀ (primeNorm_one_le v) h.ne')

abbrev RecordSubset (I : NonzeroIntegralIdeal K) :=
  {T : Finset (FinitePrime K) // T⊆idealPrimeSupport I}

def recordSubsetEquiv (I : NonzeroIntegralIdeal K) :
    RecordSubset I ≃ ↑(idealPrimeSupport I).powerset where
  toFun x := ⟨x.val,Finset.mem_powerset.mpr x.property⟩
  invFun x := ⟨x.val,Finset.mem_powerset.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem recordSubset_card (I : NonzeroIntegralIdeal K) :
    Nat.card (RecordSubset I)=2^(idealPrimeSupport I).card := by
  rw [Nat.card_congr (recordSubsetEquiv I),Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset]

abbrev RecordResidues (I : NonzeroIntegralIdeal K) (M : RecordSubset I→NonzeroIntegralIdeal K)
    (d : ℕ) := Σ T : RecordSubset I,Fin d→(𝓞 K ⧸ (M T).val)

theorem recordResidues_finite (I : NonzeroIntegralIdeal K)
    (M : RecordSubset I→NonzeroIntegralIdeal K) (d : ℕ) :
    Finite (RecordResidues I M d) := by
  let : Fintype (RecordSubset I) := Fintype.ofEquiv _ (recordSubsetEquiv I).symm
  let (T : RecordSubset I) : Finite (𝓞 K ⧸ (M T).val) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply,←Ideal.absNorm_apply]
      exact (nonzeroIdeal_norm_pos _).ne')
  infer_instance

theorem recordResidues_bound (I : NonzeroIntegralIdeal K) (M : RecordSubset I→NonzeroIntegralIdeal K)
    (d c b : ℕ) (hM : ∀ T,(M T).val.absNorm≤b*I.val.absNorm^c) :
    Finite (RecordResidues I M d) ∧
      (Nat.card (RecordResidues I M d):ℝ)≤(b:ℝ)^d*(I.val.absNorm:ℝ)^(c*d+1) := by
  have hcard (T : RecordSubset I) : Nat.card (𝓞 K ⧸ (M T).val)=(M T).val.absNorm := by
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  let : Fintype (RecordSubset I) := Fintype.ofEquiv _ (recordSubsetEquiv I).symm
  let (T : RecordSubset I) : Finite (𝓞 K ⧸ (M T).val) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (nonzeroIdeal_norm_pos _).ne')
  let (T : RecordSubset I) : Fintype (Fin d→(𝓞 K ⧸ (M T).val)) := Fintype.ofFinite _
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  simp_rw [←Nat.card_eq_fintype_card,Nat.card_pi,hcard,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow]
  calc
    _ ≤ ∑ _ : RecordSubset I,(b:ℝ)^d*(I.val.absNorm:ℝ)^(c*d) := by
      apply Finset.sum_le_sum
      intro T _
      rw [pow_mul,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM T) d
    _ = (Nat.card (RecordSubset I):ℝ)*((b:ℝ)^d*(I.val.absNorm:ℝ)^(c*d)) := by
      simp [Nat.card_eq_fintype_card,nsmul_eq_mul]
    _ ≤ _ := by
      rw [recordSubset_card,Nat.cast_pow,Nat.cast_ofNat]
      calc
        _ ≤ (I.val.absNorm:ℝ)*((b:ℝ)^d*(I.val.absNorm:ℝ)^(c*d)) :=
          mul_le_mul_of_nonneg_right (idealSupport_pow_le_norm I) (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- The total count of lattice discrepancies in the truncation, where each
term uses its own modulus. The record ideal count contributes exponent 2. -/
theorem recordResidueSum_bound (d c b : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (L : ℝ),1≤L → ∀ (M : ∀ I : NonzeroIntegralIdeal K,
      RecordSubset I→NonzeroIntegralIdeal K)
      (_hM : ∀ I T,(M I T).val.absNorm≤b*I.val.absNorm^c)
      (T : Finset (NonzeroIntegralIdeal K)), (∀ I∈T,(I.val.absNorm:ℝ)≤L) →
      ∑ I∈T,(Nat.card (RecordResidues I (M I) d):ℝ)≤C*L^(c*d+3) := by
  obtain ⟨C,hC,h⟩ := idealsOfNormLE_bound (K:=K)
  refine ⟨C*(b:ℝ)^d,by positivity,?_⟩
  intro L hL M hM T hT
  obtain ⟨hfin,hcount⟩ := h L hL
  have hcard : (T.card:ℝ)≤C*L^2 := by
    apply le_trans _ hcount
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact_mod_cast Finset.card_le_card (show T⊆hfin.toFinset from fun I hI=>hfin.mem_toFinset.mpr (hT I hI))
  calc
    _ ≤ ∑ I∈T,(b:ℝ)^d*L^(c*d+1) := Finset.sum_le_sum fun I hI=>
      (recordResidues_bound I (M I) d c b (hM I)).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hT I hI) _) (by positivity))
    _ = (T.card:ℝ)*((b:ℝ)^d*L^(c*d+1)) := by simp
    _ ≤ C*L^2*((b:ℝ)^d*L^(c*d+1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [show c*d+3=2+(c*d+1) by omega,pow_add]; ring

/-- Uniform weighted error for a finite record truncation. The exponent
restriction is precisely that of the two lattice sums in the manuscript. -/
theorem recordLatticeError_saving (d c b : ℕ) (α κ a : ℝ)
    (ha : 0<a) (_hκ : 0<κ) (hsmall : a*(c*d+3:ℕ)<κ/2) :
    ∃ C : ℝ,0≤C ∧ ∀ (Z B : ℝ),1≤Z → 0≤B →
      ∀ (M : ∀ I : NonzeroIntegralIdeal K,RecordSubset I→NonzeroIntegralIdeal K)
      (_hM : ∀ I T,(M I T).val.absNorm≤b*I.val.absNorm^c)
      (T : Finset (NonzeroIntegralIdeal K)), (∀ I∈T,(I.val.absNorm:ℝ)≤Z^a) →
      ∀ (q : NonzeroIntegralIdeal K→ℝ), (∀ I∈T, |q I|≤(Nat.card (RecordResidues I (M I) d):ℝ)*B*Z^(α-κ)) →
      |∑ I∈T,q I|≤C*B*Z^(α-κ/2) := by
  obtain ⟨C,hC,h⟩ := recordResidueSum_bound (K:=K) d c b
  refine ⟨C,hC,?_⟩
  intro Z B hZ hB M hM T hT q hq
  have hZ0 := zero_lt_one.trans_le hZ
  have ht := h (Z^a) (Real.one_le_rpow hZ ha.le) M hM T hT
  calc
    _ ≤ ∑ I∈T,|q I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I∈T,(Nat.card (RecordResidues I (M I) d):ℝ)*B*Z^(α-κ) := Finset.sum_le_sum hq
    _ = (∑ I∈T,(Nat.card (RecordResidues I (M I) d):ℝ))*B*Z^(α-κ) := by simp [Finset.sum_mul]
    _ ≤ C*(Z^a)^(c*d+3)*B*Z^(α-κ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht hB) (by positivity)
    _ = C*B*Z^(α-κ+a*(c*d+3:ℕ)) := by
      rw [←Real.rpow_mul_natCast hZ0.le,Real.rpow_add hZ0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith [hsmall])) (by positivity)

def recordWeightedError (d : ℕ) (I : NonzeroIntegralIdeal K) (M : RecordSubset I→NonzeroIntegralIdeal K)
    (w e : RecordResidues I M d→ℝ) : ℝ :=
  letI : Finite (RecordResidues I M d) := recordResidues_finite I M d
  letI : Fintype (RecordResidues I M d) := Fintype.ofFinite _
  ∑ z,w z*e z

/-- Each coefficient may depend on the entire record and residue vector.
A uniform per-coset discrepancy gives the truncated weighted saving. -/
theorem recordWeightedError_saving (d c b : ℕ) (α κ a : ℝ)
    (ha : 0<a) (hκ : 0<κ) (hsmall : a*(c*d+3:ℕ)<κ/2) :
    ∃ C : ℝ,0≤C ∧ ∀ (Z B : ℝ),1≤Z → 0≤B →
      ∀ (M : ∀ I : NonzeroIntegralIdeal K,RecordSubset I→NonzeroIntegralIdeal K)
      (_hM : ∀ I T,(M I T).val.absNorm≤b*I.val.absNorm^c)
      (T : Finset (NonzeroIntegralIdeal K)), (∀ I∈T,(I.val.absNorm:ℝ)≤Z^a) →
      ∀ (w e : ∀ I,RecordResidues I (M I) d→ℝ),
      (∀ I∈T,∀ z,|w I z|≤1) → (∀ I∈T,∀ z,|e I z|≤B*Z^(α-κ)) →
      |∑ I∈T,recordWeightedError d I (M I) (w I) (e I)|≤C*B*Z^(α-κ/2) := by
  obtain ⟨C,hC,h⟩ := recordLatticeError_saving (K:=K) d c b α κ a ha hκ hsmall
  refine ⟨C,hC,?_⟩
  intro Z B hZ hB M hM T hT w e hw he
  apply h Z B hZ hB M hM T hT
  intro I hI
  let : Finite (RecordResidues I (M I) d) := recordResidues_finite I (M I) d
  let : Fintype (RecordResidues I (M I) d) := Fintype.ofFinite _
  change |∑ z : RecordResidues I (M I) d,w I z*e I z|≤_
  calc
    _ ≤ ∑ z : RecordResidues I (M I) d,|w I z*e I z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : RecordResidues I (M I) d,B*Z^(α-κ) := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul]
      exact (mul_le_mul (hw I hI z) (he I hI z) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by simp [Nat.card_eq_fintype_card,mul_assoc]

end SelmerRank
