import SelmerRank.LocalIdealSeries
import SelmerRank.PrimeSeries

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem integralIdeal_invNormSq_summable :
    Summable (fun I : NonzeroIntegralIdeal K => 1/(I.val.absNorm:ℝ)^2) := by
  let r (v : FinitePrime K) : ℝ := (primeNorm v^2)⁻¹
  have hr0 (v : FinitePrime K) : 0≤r v := by positivity
  have hr (v : FinitePrime K) : r v≤1/4 := by
    unfold r
    have hp : 4≤primeNorm v^2 := by nlinarith [primeNorm_two_le v]
    simpa [one_div] using (inv_le_inv₀ (by linarith : 0<primeNorm v^2) (by norm_num : (0:ℝ)<4)).mpr hp
  have hgeom (v : FinitePrime K) : |r v|<1 := by rw [abs_of_nonneg (hr0 v)]; linarith [hr v]
  let f (v : FinitePrime K) (j : ℕ) := r v^(j+1)
  have hf (v : FinitePrime K) : Summable (f v) := by
    simpa only [f,pow_succ] using (summable_geometric_of_abs_lt_one (hgeom v)).mul_right (r v)
  have hsum (v : FinitePrime K) : (∑' j, f v j) ≤ 2*r v := by
    simp only [f,pow_succ,tsum_mul_right,tsum_geometric_of_abs_lt_one (hgeom v)]
    have hb : 0 < 1-r v := by linarith [hr v]
    have hh : (1-r v)⁻¹≤2 := by
      have hh := (inv_le_inv₀ hb (by norm_num : (0:ℝ)<1/2)).mpr (show (1:ℝ)/2≤1-r v by linarith [hr v])
      norm_num at hh ⊢
      exact hh
    exact mul_le_mul_of_nonneg_right hh (hr0 v)
  have hs : Summable (fun v : FinitePrime K=>∑' j, f v j) := by
    apply Summable.of_nonneg_of_le (fun v=>tsum_nonneg fun j=>pow_nonneg (hr0 v) _) hsum
    simpa [r,one_div] using (primeNorm_series (K:=K) (s:=2) (by norm_num)).mul_left 2
  let F (a : LocalExponentList K) := ∏ v : a.1, f v.val (a.2 v)
  have hF : Summable F := by
    rw [summable_sigma_of_nonneg (fun a=>Finset.prod_nonneg fun v _=>pow_nonneg (hr0 v.val) _)]
    have h (S : Finset (FinitePrime K)) : HasSum
        (fun a : S→ℕ=>F ⟨S,a⟩) (∏ v∈S,∑' j,f v j) := by
      rw [← Finset.prod_attach S (fun v=>∑' j,f v j)]
      exact hasSum_pi_product (fun v : S=>f v.val) (fun v=>hf v.val)
        (fun v j=>pow_nonneg (hr0 v.val) _)
    refine ⟨fun S=>(h S).summable,?_⟩
    change Summable (fun S : Finset (FinitePrime K)=>∑' a : S→ℕ,F ⟨S,a⟩)
    simp_rw [(h _).tsum_eq]
    exact summable_finsetProd_of_summable_nonneg (fun v=>tsum_nonneg fun j=>pow_nonneg (hr0 v) _) hs
  apply (hF.comp_injective idealExponentList_injective).congr
  intro I
  rw [idealNorm_prod]
  change (∏ v : idealPrimeSupport I,r v.val^(idealPrimeMultiplicity I v.val-1+1)) =
    1/(∏ v∈idealPrimeSupport I,primeNorm v^(idealPrimeMultiplicity I v))^2
  change (∏ v ∈ (idealPrimeSupport I).attach,r v.val^(idealPrimeMultiplicity I v.val-1+1)) = _
  rw [Finset.prod_attach (idealPrimeSupport I) (fun v=>r v^(idealPrimeMultiplicity I v-1+1))]
  rw [← Finset.prod_pow,one_div,← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  have hp := (mem_idealPrimeSupport I v).mp hv
  rw [show idealPrimeMultiplicity I v-1+1=idealPrimeMultiplicity I v by omega]
  unfold r
  rw [inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]

def idealsOfNormLE (L : ℝ) : Set (NonzeroIntegralIdeal K) :=
  {I | (I.val.absNorm:ℝ)≤L}

theorem idealsOfNormLE_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ L≥1, (idealsOfNormLE (K:=K) L).Finite ∧
      ((idealsOfNormLE (K:=K) L).ncard:ℝ)≤C*L^2 := by
  let f (I : NonzeroIntegralIdeal K) := 1/(I.val.absNorm:ℝ)^2
  have hf := integralIdeal_invNormSq_summable (K:=K)
  let C := ∑' I, f I
  have hc : 0≤C := tsum_nonneg fun I=>by positivity
  refine ⟨C,hc,?_⟩
  intro L _hL
  have hfin : (idealsOfNormLE (K:=K) L).Finite := by
    apply ((Ideal.finite_setOfPred_absNorm_le (S:=𝓞 K) (⌈L⌉₊)).preimage Subtype.val_injective.injOn).subset
    intro I hI
    exact_mod_cast (show (I.val.absNorm:ℝ)≤⌈L⌉₊ from hI.trans (Nat.le_ceil L))
  refine ⟨hfin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hterm (I : NonzeroIntegralIdeal K) (hI : I∈hfin.toFinset) : 1≤L^2*f I := by
    have hn : 0<(I.val.absNorm:ℝ) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors ⟨I.val,mem_nonZeroDivisors_of_ne_zero I.property⟩
    have h : (I.val.absNorm:ℝ)≤L := hfin.mem_toFinset.mp hI
    unfold f
    rw [mul_one_div,le_div_iff₀ (pow_pos hn _),one_mul]
    exact pow_le_pow_left₀ hn.le h 2
  calc
    _ = ∑ I∈hfin.toFinset,(1:ℝ) := by simp
    _ ≤ ∑ I∈hfin.toFinset,L^2*f I := Finset.sum_le_sum hterm
    _ ≤ C*L^2 := by
      rw [←Finset.mul_sum,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun _ _=>by positivity)) (by positivity)

end SelmerRank
