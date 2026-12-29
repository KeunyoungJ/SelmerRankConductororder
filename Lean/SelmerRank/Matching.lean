import SelmerRank.FiniteRank

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace SelmerRank

variable {ι J : Type} (S : Finset ι) (key : ι → J) (sign : ι → Bool)
variable (active : J → Bool)

def fiber (j : J) : Finset ι := by classical exact S.filter fun x => key x = j

def signFiber (j : J) (b : Bool) : Finset ι := by
  classical exact (fiber S key j).filter fun x => sign x = b

def signCount (j : J) (b : Bool) : ℕ := (signFiber S key sign j b).card

def matchedCount (j : J) : ℕ :=
  min (signCount S key sign j false) (signCount S key sign j true)

/-- The gate omits full fibers such as the exceptional axes. -/
def matchingWeight (x : ι) : ℝ :=
  if active (key x) then (matchedCount S key sign (key x) : ℝ) /
    signCount S key sign (key x) (sign x) else 0

theorem matchingWeight_bounds (x : ι) :
    0 ≤ matchingWeight S key sign active x ∧ matchingWeight S key sign active x ≤ 1 := by
  unfold matchingWeight
  split
  · have hle : matchedCount S key sign (key x) ≤ signCount S key sign (key x) (sign x) := by
      unfold matchedCount
      cases sign x
      · exact min_le_left _ _
      · exact min_le_right _ _
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
  · norm_num

theorem matchingWeight_sum (j : J) (b : Bool) :
    ∑ x ∈ signFiber S key sign j b, matchingWeight S key sign active x =
      if active j then (matchedCount S key sign j : ℝ) else 0 := by
  classical
  have hconst : ∀ x ∈ signFiber S key sign j b,
      matchingWeight S key sign active x =
        if active j then (matchedCount S key sign j : ℝ) / signCount S key sign j b else 0 := by
    intro x hx
    simp only [signFiber, fiber, Finset.mem_filter] at hx
    simp [matchingWeight, hx.1.2, hx.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  split
  · rename_i h
    by_cases hzero : signCount S key sign j b = 0
    · have hm : matchedCount S key sign j = 0 := by
        unfold matchedCount
        cases b <;> simp [hzero]
      change (signCount S key sign j b : ℝ) * _ = _
      simp [hzero, hm]
    · have hc : (signCount S key sign j b : ℝ) ≠ 0 := by exact_mod_cast hzero
      change (signCount S key sign j b : ℝ) * _ = _
      field_simp
  · simp

theorem sum_fiber_signs (j : J) (f : ι → ℝ) :
    (∑ x ∈ signFiber S key sign j false, f x) +
      (∑ x ∈ signFiber S key sign j true, f x) = ∑ x ∈ fiber S key j, f x := by
  classical
  unfold signFiber
  rw [show (fiber S key j).filter (fun x => sign x = true) =
      (fiber S key j).filter (fun x => ¬ sign x = false) by
        ext x
        cases sign x <;> simp]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem matchingWeight_fiber_sum (j : J) :
    ∑ x ∈ fiber S key j, matchingWeight S key sign active x =
      2 * if active j then (matchedCount S key sign j : ℝ) else 0 := by
  rw [← sum_fiber_signs S key sign, matchingWeight_sum, matchingWeight_sum, two_mul]

/-- The parity partition can agree with the sign partition or swap its two parts.
Only active fibers are required to satisfy the relative parity condition. -/
theorem parityWeight_sum (n : ι → ℕ)
    (hrel : ∀ x ∈ S, ∀ y ∈ S, key x = key y → active (key x) = true →
      (parity (n x) = parity (n y) ↔ sign x = sign y)) :
    2 * (∑ x ∈ S, matchingWeight S key sign active x * parity (n x)) =
      ∑ x ∈ S, matchingWeight S key sign active x := by
  classical
  have hfiber (j : J) :
      2 * (∑ x ∈ fiber S key j, matchingWeight S key sign active x * parity (n x)) =
        ∑ x ∈ fiber S key j, matchingWeight S key sign active x := by
    by_cases ha : active j = true
    · by_cases hnone : matchedCount S key sign j = 0
      · have hz : ∀ x ∈ fiber S key j, matchingWeight S key sign active x = 0 := by
          intro x hx
          simp only [fiber, Finset.mem_filter] at hx
          simp [matchingWeight, hx.2, hnone]
        rw [Finset.sum_congr rfl (g := fun _ => 0) (fun x hx => by rw [hz x hx, zero_mul]),
          Finset.sum_congr rfl hz]
        simp
      · have hnfalse : (signFiber S key sign j false).Nonempty := by
          apply Finset.card_ne_zero.mp
          intro hz
          exact hnone (by simp [matchedCount, signCount, hz])
        have hntrue : (signFiber S key sign j true).Nonempty := by
          apply Finset.card_ne_zero.mp
          intro hz
          exact hnone (by simp [matchedCount, signCount, hz])
        obtain ⟨a, hA⟩ := hnfalse
        obtain ⟨b, hB⟩ := hntrue
        have hA' := hA
        have hB' := hB
        simp only [signFiber, fiber, Finset.mem_filter] at hA' hB'
        have hneq : parity (n a) ≠ parity (n b) := by
          intro he
          have hh := (hrel a hA'.1.1 b hB'.1.1 (hA'.1.2.trans hB'.1.2.symm)
            (by rw [hA'.1.2,ha])).mp he
          simp [hA'.2,hB'.2] at hh
        have hp : parity (n a) + parity (n b) = 1 := by
          rcases parity_cases (n a) with h | h
          · rcases parity_cases (n b) with h' | h'
            · exact (hneq (h.trans h'.symm)).elim
            · rw [h,h']; norm_num
          · rcases parity_cases (n b) with h' | h'
            · rw [h,h']; norm_num
            · exact (hneq (h.trans h'.symm)).elim
        have hconst (c : ι) (s : Bool) (hc : c ∈ signFiber S key sign j s) :
            ∑ x ∈ signFiber S key sign j s, matchingWeight S key sign active x * parity (n x) =
            (matchedCount S key sign j : ℝ)*parity (n c) := by
          simp only [signFiber, fiber, Finset.mem_filter] at hc
          calc
            _ = ∑ x ∈ signFiber S key sign j s, matchingWeight S key sign active x * parity (n c) := by
              apply Finset.sum_congr rfl
              intro x hx
              simp only [signFiber, fiber, Finset.mem_filter] at hx
              rw [(hrel x hx.1.1 c hc.1.1 (hx.1.2.trans hc.1.2.symm)
                (by rw [hx.1.2,ha])).mpr (hx.2.trans hc.2.symm)]
            _ = _ := by rw [← Finset.sum_mul, matchingWeight_sum]; simp [ha]
        rw [← sum_fiber_signs S key sign, hconst a false hA, hconst b true hB,
          matchingWeight_fiber_sum]
        simp only [ha, ite_true]
        rw [← mul_add, hp, mul_one]
    · have hz : ∀ x ∈ fiber S key j, matchingWeight S key sign active x = 0 := by
        intro x hx
        simp only [fiber, Finset.mem_filter] at hx
        simp [matchingWeight, hx.2, ha]
      rw [Finset.sum_congr rfl (g := fun _ => 0) (fun x hx => by rw [hz x hx, zero_mul]),
        Finset.sum_congr rfl hz]
      simp
  have hmap : ∀ x ∈ S, key x ∈ S.image key := fun x hx => Finset.mem_image_of_mem key hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun x => matchingWeight S key sign active x * parity (n x)),
    ← Finset.sum_fiberwise_of_maps_to hmap (matchingWeight S key sign active),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hfiber j

theorem parityWeight_mean (n : ι → ℕ)
    (hrel : ∀ x ∈ S, ∀ y ∈ S, key x = key y → active (key x) = true →
      (parity (n x) = parity (n y) ↔ sign x = sign y)) :
    mean S (fun x => matchingWeight S key sign active x * parity (n x)) =
      mean S (matchingWeight S key sign active) / 2 := by
  have h := parityWeight_sum S key sign active n hrel
  unfold mean
  rw [← h, mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

section Coarsening

variable {L : Type} (g : J → L)

/-- Grouped by a coarser orbit, the two sign masses remain equal. -/
theorem coarse_sign_sum (l : L) (b : Bool) :
    ∑ x ∈ signFiber S (g ∘ key) sign l b, matchingWeight S key sign active x =
      ∑ j ∈ (S.image key).filter (fun j => g j = l),
        if active j then (matchedCount S key sign j : ℝ) else 0 := by
  classical
  have hmap : ∀ x ∈ signFiber S (g ∘ key) sign l b,
      key x ∈ (S.image key).filter (fun j => g j = l) := by
    intro x hx
    simp only [signFiber, fiber, Finset.mem_filter, Function.comp_apply] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem key hx.1.1,hx.1.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j hj
  have heq : (signFiber S (g ∘ key) sign l b).filter (fun x => key x = j) =
      signFiber S key sign j b := by
    ext x
    simp only [signFiber,fiber,Finset.mem_filter,Function.comp_apply] at *
    constructor
    · intro hx
      exact ⟨⟨hx.1.1.1,hx.2⟩,hx.1.2⟩
    · intro hx
      refine ⟨⟨⟨hx.1.1,?_⟩,hx.2⟩,hx.1.2⟩
      rw [hx.1.2,hj.2]
  rw [heq,matchingWeight_sum]

theorem matched_mono :
    ∑ x ∈ S, matchingWeight S key sign active x ≤
      ∑ x ∈ S, matchingWeight S (g ∘ key) sign (fun _ => true) x := by
  classical
  let W := matchingWeight S key sign active
  have hfiber (l : L) : ∑ x ∈ fiber S (g ∘ key) l, W x ≤
      ∑ x ∈ fiber S (g ∘ key) l, matchingWeight S (g ∘ key) sign (fun _ => true) x := by
    have heq : ∑ x ∈ signFiber S (g ∘ key) sign l false, W x =
        ∑ x ∈ signFiber S (g ∘ key) sign l true, W x := by
      dsimp [W]
      rw [coarse_sign_sum, coarse_sign_sum]
    have hle (b : Bool) : ∑ x ∈ signFiber S (g ∘ key) sign l b, W x ≤
        (signCount S (g ∘ key) sign l b : ℝ) := by
      calc
        _ ≤ ∑ _x ∈ signFiber S (g ∘ key) sign l b, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (matchingWeight_bounds S key sign active x).2
        _ = _ := by simp [signCount]
    have hm : ∑ x ∈ signFiber S (g ∘ key) sign l false, W x ≤
        (matchedCount S (g ∘ key) sign l : ℝ) := by
      unfold matchedCount
      rw [Nat.cast_min]
      exact le_min (hle false) (heq ▸ hle true)
    rw [← sum_fiber_signs S (g ∘ key) sign l W, matchingWeight_fiber_sum]
    simp only [ite_true]
    rw [← heq]
    linarith
  have hmap : ∀ x ∈ S, (g ∘ key) x ∈ S.image (g ∘ key) :=
    fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap W,
    ← Finset.sum_fiberwise_of_maps_to hmap (matchingWeight S (g ∘ key) sign (fun _ => true))]
  exact Finset.sum_le_sum fun l _ => hfiber l

theorem matchingWeight_mean_full :
    mean S (matchingWeight S key sign (fun _ => true)) =
      (↑(∑ j ∈ S.image key, 2 * matchedCount S key sign j) : ℝ) / S.card := by
  classical
  unfold mean
  congr 1
  have hmap : ∀ x ∈ S, key x ∈ S.image key := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap (matchingWeight S key sign (fun _ => true))]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  change ∑ x ∈ fiber S key j, matchingWeight S key sign (fun _ => true) x = _
  rw [matchingWeight_fiber_sum]
  rfl

end Coarsening

end SelmerRank
