import SelmerRank.HigherRecordPairTail
import SelmerRank.HigherBodyMajorant

/-! Partition the actual exact-order indices by the pair record.
The compact body is used only for the retained indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open ContentShell QuarticComparison
variable {K : Type} [Field K] [NumberField K]

namespace UpperError
variable {f g : ℝ → ℝ → ℝ}

theorem add (hf : UpperError f) (hg : UpperError g) : UpperError (fun X Z => f X Z + g X Z) := by
  obtain ⟨a,B,T,ha,ha',hB,hT,hf⟩ := hf
  obtain ⟨b,C,Y,hb,hb',hC,hY,hg⟩ := hg
  refine ⟨max a b,B+C,max T Y,ha.trans_le (le_max_left _ _),max_lt ha' hb',
    add_nonneg hB hC,hT.trans (le_max_left _ _),fun X Z hX hZ => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hZ
  have hz : 1 ≤ Z := by linarith
  rw [add_mul]
  exact add_le_add ((hf X Z hX h₁).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hz (le_max_left _ _)) hB))
    ((hg X Z hX h₂).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz (le_max_right _ _)) hC))

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i, UpperError (f i)) : UpperError (fun X Z => ∑ i ∈ s, f i X Z) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1/2,0,2,by norm_num,by norm_num,le_rfl,le_rfl,?_⟩
    simp
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

end UpperError

variable (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ)

def kept (X Z : ℝ) := selected hC m U c X Z \ omitted hC m U c S b X Z

abbrev Retained (X Z : ℝ) := Σ p : ↥(kept hC m U c S b X Z),
  {a : SelmerClasses (shortCurve (pairClass p.val).out) m // addOrderOf a = m}

theorem kept_mem (X Z : ℝ) (i : Retained hC m U c S b X Z) :
    i.1.val ∈ tested hC U c X Z ∧
    rawRecordNorm S i.1.val ≤ orderProduct (recordFixedOrder (chosenContent c) S) * (2*Z)^(b/2) := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp i.1.property
  obtain ⟨hg,hi⟩ := Finset.mem_filter.mp he
  exact ⟨Finset.mem_filter.mpr ⟨hg,hi.2⟩,le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩)⟩

theorem partition (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) m))
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1) (X Z : ℝ) (hZ : 0 ≤ Z) :
    contentShell hC m U c X Z = (Nat.card (Retained hC m U c S b X Z):ℝ) +
      ∑ p ∈ omitted hC m U c S b X Z, classExactOrderCount m (pairClass p) := by
  let : ∀ p : ↥(kept hC m U c S b X Z), Finite (SelmerClasses (shortCurve (pairClass p.val).out) m) :=
    fun _ => hfin _
  let : ∀ p : ↥(kept hC m U c S b X Z), Fintype
    {a : SelmerClasses (shortCurve (pairClass p.val).out) m // addOrderOf a = m} :=
    fun _ => Fintype.ofFinite _
  have h : contentShell hC m U c X Z =
      ∑ p ∈ selected hC m U c X Z, classExactOrderCount m (pairClass p) := by
    unfold contentShell
    dsimp only
    rw [← Finset.sum_sdiff_eq_sub (QuarticDescent.exactRawSample_mono_height hC _ X (by linarith)),
      selected,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hU X (pairClass p) with he|he <;> by_cases ht : rationalTorsionException m (pairClass p) <;>
      simp [exactWeight,he,ht]
  rw [h,Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  simp_rw [←Nat.card_eq_fintype_card]
  change _ = (∑ p : ↥(kept hC m U c S b X Z), classExactOrderCount m (pairClass p.val)) + _
  rw [←Finset.attach_eq_univ,Finset.sum_attach _ (fun p => classExactOrderCount m (pairClass p))]
  exact (Finset.sum_sdiff (Finset.filter_subset _ _)).symm

theorem tail_transfer
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) m))
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (A : ℝ → ℝ → ℝ) (hA : OpenAITheoremAForFixedExtension K)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hm : 1 ≤ m) (hm' : m ≤ 5) (hb : 0 < b) (hb' : b ≤ 1)
    (ht : UpperError (fun X Z => (Nat.card (Retained hC m U c S b X Z):ℝ) - A X Z)) :
    UpperError (fun X Z => contentShell hC m U c X Z - A X Z) := by
  obtain ⟨a,D,T,ha,ha',hD,hT,h⟩ := ht.add
    (omitted_index hC m U c S b hA hS hred hI C hf hm hm' hb hb')
  refine ⟨a,D,T,ha,ha',hD,hT,fun X Z hx hz => ?_⟩
  dsimp only
  rw [partition hC m U c S b hfin hU X Z (by linarith),add_sub_right_comm]
  exact h X Z hx hz

theorem body_transfer (L A : ClassGroup (𝓞 K) → ℝ → ℝ → ℝ)
    (R : ℝ → ℝ → ℝ)
    (he : ∀ X Z, (m:ℝ)*R X Z = ∑ c, L c X Z)
    (ht : ∀ c, UpperError (fun X Z => contentShell hC m U c X Z - A c X Z))
    (hb : ∀ c, UpperError (fun X Z => A c X Z - L c X Z))
    (hv : UniformShellSaving (fun X Z => (∑ c, pairSum hC U c X Z) - R X Z)) :
    OneSidedRank.RawUpper hC m U := by
  refine split_upper hC m U (fun X Z => ∑ c, A c X Z) R ?_ ?_ hv
  · simpa only [Finset.sum_sub_distrib] using UpperError.sum Finset.univ _ ht
  · simpa only [Finset.sum_sub_distrib,he] using UpperError.sum Finset.univ _ hb

theorem full_transfer (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (A : ClassGroup (𝓞 K) → ℝ → ℝ → ℝ) (α V a D : ℝ) (hm : 0 < m)
    (hV : α*V = m) (ha : 0 < a) (ha' : a < 5/6) (hD : 0 ≤ D)
    (R : ℝ → ℝ) (hR : ∀ M w Z : ℝ, 0 < Z → |w| ≤ M*Z^(5/6:ℝ) →
      |V*w - R Z*w| ≤ M*D*Z^a)
    (ht : ∀ c, UpperError (fun X Z => contentShell hC m U c X Z - A c X Z))
    (hb : ∀ c, UpperError (fun X Z => A c X Z - α*R Z*L X Z)) :
    OneSidedRank.RawUpper hC m U := by
  refine body_transfer hC m U (fun _ X Z => α*R Z*L X Z) A _
    (fun X Z => ?_) ht hb (pair_restore hC U L hL m α V a D (by exact_mod_cast hm)
      hV ha ha' hD R hR)
  rw [←Finset.mul_sum]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp


end SelmerRank.HigherSiegel
