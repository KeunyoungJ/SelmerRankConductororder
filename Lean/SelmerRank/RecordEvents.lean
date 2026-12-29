import SelmerRank.TwistRecordData

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def localRecordAt (hC : LocalConductorInput K) (S : Finset (FinitePrime K)) (v : FinitePrime K)
    (p : LocalIntegers v × LocalIntegers v) : Option (ℕ × ℕ) :=
  if v ∈ S ∨ 2 ≤ (localDiscConductorData hC v p).1 then some (localDiscConductorData hC v p) else none

theorem localRecordAt_eq (hC : LocalConductorInput K) (S : Finset (FinitePrime K))
    (x : FiniteLocalSpace K) (v : FinitePrime K) :
    localRecordAt hC S v (x v) = localRecord hC S x v := rfl

theorem localRecordAt_fiber_measurable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (S : Finset (FinitePrime K)) (v : FinitePrime K) (b : Option (ℕ × ℕ)) :
    MeasurableSet {p ∈ localGoodPair v | localRecordAt hC S v p = b} := by
  apply localGood_fiber_measurable
  intro L
  obtain ⟨n,hn⟩ := localDiscConductorData_uniform hC hS v L
  refine ⟨n,?_⟩
  intro p hp q hq he
  have hh := hn p hp q hq he
  unfold localRecordAt
  rw [hh]

def finiteRecordEvent (hC : LocalConductorInput K) (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (a : DiscConductorRecord K) : Set (FiniteLocalSpace K) :=
  {x | (∀ v, x v ∈ localGoodPair v) ∧ localRecord hC (twistSpecialPrimes H Γ) x = recordValue a}

theorem finiteRecordEvent_measurable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K) :
    MeasurableSet (finiteRecordEvent hC H Γ a) := by
  let := finitePrime_countable (K := K)
  have he : finiteRecordEvent hC H Γ a = ⋂ v : FinitePrime K, (fun x : FiniteLocalSpace K => x v) ⁻¹'
      {p ∈ localGoodPair v | localRecordAt hC (twistSpecialPrimes H Γ) v p = recordValue a v} := by
    ext x
    simp [finiteRecordEvent,localRecordAt_eq,funext_iff,forall_and]
  rw [he]
  exact MeasurableSet.iInter fun v => (localRecordAt_fiber_measurable hC hS _ v _).preimage (measurable_pi_apply v)

def ramifiedRecordEvent {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (b : RamifiedTestRecord H Γ) : Set (FiniteLocalSpace K) :=
  {x | ∀ (d : Γ.val) (v : ramifiedPlaces H (squareClassRepresentative d.val)),
      x v.val ∈ localGoodPair v.val ∧ localRootTestData R v.val (squareClassRepresentative d.val) (x v.val) = b d v}

theorem ramifiedRecordEvent_measurable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (b : RamifiedTestRecord H Γ) :
    MeasurableSet (ramifiedRecordEvent R H Γ b) := by
  let := Γ.property
  have he : ramifiedRecordEvent R H Γ b = ⋂ d : Γ.val, ⋂ v : ramifiedPlaces H (squareClassRepresentative d.val),
      (fun x : FiniteLocalSpace K => x v.val) ⁻¹'
        {p ∈ localGoodPair v.val | localRootTestData R v.val (squareClassRepresentative d.val) p = b d v} := by
    ext x
    simp [ramifiedRecordEvent]
  rw [he]
  exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun v =>
    (localRootTest_fiber_measurable R H hR v.val (squareClassRepresentative d.val) (b d v)).preimage
      (measurable_pi_apply v.val)

def radialRecord (j : ℕ) : Set ℝ := Ico (1/((j:ℝ)+2)) (1/((j:ℝ)+1))

theorem radialRecord_pos (j : ℕ) (t : ℝ) (ht : t ∈ radialRecord j) :
    0 < t ∧ t < 1 := by
  exact ⟨(by positivity : 0 < (1:ℝ)/((j:ℝ)+2)).trans_le ht.1,
    ht.2.trans_le (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by positivity))⟩

theorem radialRecord_unique {j k : ℕ} {t : ℝ} (hj : t ∈ radialRecord j) (hk : t ∈ radialRecord k) : j = k := by
  by_contra he
  wlog hjk : j < k generalizing j k
  · exact this hk hj (Ne.symm he) (lt_of_le_of_ne (le_of_not_gt hjk) (Ne.symm he))
  have hh : (j:ℝ)+2 ≤ (k:ℝ)+1 := by exact_mod_cast (show j+2 ≤ k+1 by omega)
  have h := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by positivity) hh)
  exact (not_lt_of_ge (h.trans hj.1)) hk.2

theorem radialRecord_exists {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ j : ℕ, t ∈ radialRecord j := by
  let n := ⌈t⁻¹⌉₊
  have hn : (t⁻¹:ℝ) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) < t⁻¹+1 := Nat.ceil_lt_add_one (by positivity)
  have hn₂ : 2 ≤ n := by
    have hi := one_lt_inv₀ ht |>.mpr ht'
    by_contra! h
    have hh : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith
  let j := n-2
  have he : (j:ℝ)+2 = n := by exact_mod_cast Nat.sub_add_cancel hn₂
  have he' : (j:ℝ)+1 = n-1 := by linarith
  refine ⟨j,?_⟩
  change 1/((j:ℝ)+2) ≤ t ∧ t < 1/((j:ℝ)+1)
  rw [he]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · rw [one_div,inv_le_iff_one_le_mul₀ hn0]
    rw [inv_le_iff_one_le_mul₀ ht] at hn
    simpa [mul_comm] using hn
  · rw [lt_div_iff₀ (by positivity),he']
    have hh : (n:ℝ)-1 < t⁻¹ := by linarith
    have hh' := mul_lt_mul_of_pos_left hh ht
    rwa [mul_inv_cancel₀ ht.ne'] at hh'

def radialRecordEvent (H : HilbertInput K) (Γ : FiniteTwistGroup K) (b : RamifiedTestRecord H Γ)
    (j : ℕ) (f : Γ.val → Bool) : Set ℝ :=
  {t | t ∈ radialRecord j ∧ ∀ d : Γ.val, decide (t*recordCost H Γ b d < 1) = f d}

theorem radialRecordEvent_measurable (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (b : RamifiedTestRecord H Γ) (j : ℕ) (f : Γ.val → Bool) :
    MeasurableSet (radialRecordEvent H Γ b j f) := by
  let := Γ.property
  have he : radialRecordEvent H Γ b j f = radialRecord j ∩
      ⋂ d : Γ.val, {t | decide (t*recordCost H Γ b d < 1) = f d} := by ext t; simp [radialRecordEvent]
  rw [he]
  refine measurableSet_Ico.inter (MeasurableSet.iInter fun d => ?_)
  cases h : f d
  · have he : {t : ℝ | decide (t*recordCost H Γ b d < 1) = false} =
      {t | 1 ≤ t*recordCost H Γ b d} := by ext t; simp
    rw [he]
    exact measurableSet_le measurable_const (measurable_id.mul_const _)
  · have he : {t : ℝ | decide (t*recordCost H Γ b d < 1) = true} =
      {t | t*recordCost H Γ b d < 1} := by ext t; simp
    rw [he]
    exact measurableSet_lt (measurable_id.mul_const _) measurable_const

end SelmerRank
