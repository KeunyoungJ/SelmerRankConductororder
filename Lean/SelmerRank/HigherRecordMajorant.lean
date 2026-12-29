import SelmerRank.RepresentationPointTail

/-! A nonnegative majorant for the signed record sieve. An incomplete
set of small records is covered by the first larger sets obtainable
by adjoining just one further prime of small cost. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {ι : Type}

theorem powerset_three (J : Finset ι) :
    ∑ T ∈ J.powerset, (2:ℝ)^T.card = 3^J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_powerset_insert ha,Finset.card_insert_of_notMem ha,pow_succ]
    have h : (∑ T ∈ J.powerset,(2:ℝ)^(insert a T).card) = 2*(∑ T ∈ J.powerset,(2:ℝ)^T.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hT h)),pow_succ,mul_comm]
    rw [h,ih]
    ring

theorem cover (B C : Finset (Finset ι)) (h : ∀ T ∈ B, ∃ J ∈ C, T ⊆ J) :
    ∑ T ∈ B, (2:ℝ)^T.card ≤ ∑ J ∈ C, (3:ℝ)^J.card := by
  calc
    _ ≤ ∑ T ∈ B, ∑ J ∈ C, if T ⊆ J then (2:ℝ)^T.card else 0 := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨J,hJ,hTJ⟩ := h T hT
      calc
        _ = (if T ⊆ J then (2:ℝ)^T.card else 0) := (ite_eq_left hTJ).symm
        _ ≤ _ := Finset.single_le_sum
          (f:=fun J => if T ⊆ J then (2:ℝ)^T.card else 0) (fun J _ => by split <;> positivity) hJ
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro J _
      rw [←powerset_three,←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun T hT => Finset.mem_powerset.mpr (Finset.mem_filter.mp hT).2) (fun _ _ _ => by positivity)

def small (A : Finset ι) (N : Finset ι → ℝ) (Y : ℝ) :=
  A.powerset.filter (fun T => N T ≤ Y)

def band (A : Finset ι) (N : Finset ι → ℝ) (Y : ℝ) :=
  A.powerset.filter (fun J => Y < N J ∧ N J ≤ Y^2)

theorem small_or_extend (A : Finset ι) (N : Finset ι → ℝ) (Y : ℝ) (hY : 0 < Y)
    (hn : ∀ T, 0 ≤ N T) (hN : ∀ T U, T ⊆ U → N T ≤ N U)
    (hi : ∀ T a, N (insert a T) ≤ N T * N {a}) :
    (∃ P : Finset ι, small A N Y = P.powerset) ∨ ∀ T ∈ small A N Y, ∃ J ∈ band A N Y, T ⊆ J := by
  let P := A.filter (fun a => N {a} ≤ Y)
  have sub (T : Finset ι) (hT : T ∈ small A N Y) : T ⊆ P := by
    obtain ⟨hA,ht⟩ := Finset.mem_filter.mp hT
    exact fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hA ha,
      (hN _ _ (Finset.singleton_subset_iff.mpr ha)).trans ht⟩
  by_cases hp : N P ≤ Y
  · left
    refine ⟨P,Finset.ext fun T => ⟨fun hT => Finset.mem_powerset.mpr (sub _ hT),?_⟩⟩
    intro hT
    have h := Finset.mem_powerset.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h.trans (Finset.filter_subset _ _)),
      (hN _ _ h).trans hp⟩
  right
  intro T hT
  let B := (small A N Y).filter (fun U => T ⊆ U)
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image B Finset.card
    ⟨T,Finset.mem_filter.mpr ⟨hT,Finset.Subset.refl _⟩⟩
  obtain ⟨hu,htu⟩ := Finset.mem_filter.mp hU
  obtain ⟨ha,hy⟩ := Finset.mem_filter.mp hu
  have hp' : ¬P ⊆ U := fun h => hp ((hN _ _ h).trans hy)
  obtain ⟨a,hap,hau⟩ := Finset.not_subset.mp hp'
  obtain ⟨haA,hay⟩ := Finset.mem_filter.mp hap
  have hsub : insert a U ⊆ A := Finset.insert_subset haA (Finset.mem_powerset.mp ha)
  have hh : T ⊆ insert a U := htu.trans (Finset.subset_insert _ _)
  refine ⟨insert a U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,?_,?_⟩,hh⟩
  · by_contra! hz
    have he := hmax (insert a U) (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hz⟩,hh⟩)
    rw [Finset.card_insert_of_notMem hau] at he
    omega
  · rw [sq]
    exact (hi _ _).trans (mul_le_mul hy hay (hn _) hY.le)

theorem nonnegative (A : Finset ι) (N : Finset ι → ℝ) (Y : ℝ) (hY : 0 < Y)
    (hn : ∀ T, 0 ≤ N T) (hN : ∀ T U, T ⊆ U → N T ≤ N U)
    (hi : ∀ T a, N (insert a T) ≤ N T * N {a}) (f : Finset ι → ℝ)
    (hf : ∀ T, 0 ≤ f T ∧ f T ≤ 1) :
    0 ≤ (∑ T ∈ small A N Y, recordDifference f T) + ∑ J ∈ band A N Y, (3:ℝ)^J.card := by
  rcases small_or_extend A N Y hY hn hN hi with ⟨P,hP⟩|h
  · rw [hP,recordDifference_exact]
    exact add_nonneg (hf _).1 (Finset.sum_nonneg fun _ _ => by positivity)
  · have he := (Finset.abs_sum_le_sum_abs (recordDifference f) (small A N Y)).trans
      ((Finset.sum_le_sum fun T _ => recordDifference_abs f T
        (fun J _ => abs_le.mpr ⟨by linarith [(hf J).1],(hf J).2⟩)).trans (cover _ _ h))
    linarith [neg_le_abs (∑ T ∈ small A N Y, recordDifference f T)]

open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} (D : HomogeneousDiscriminant n e)
    (S : Finset (FinitePrime K)) (x : AdelicVectors K (n+1))

def size (T : Finset (FinitePrime K)) := ((D.selectedIdeal S x T).val.absNorm:ℝ)

theorem size_insert (T : Finset (FinitePrime K)) (a : FinitePrime K) :
    size D S x (insert a T) ≤ size D S x T * size D S x {a} := by
  have h (U : Finset (FinitePrime K)) :
      size D S x U = orderProduct (fun v => (D.selectedOrder S x U v:ℤ)) :=
    idealOfOrders_norm _ (D.selectedOrder_cofinite S x U)
  have hf (U : Finset (FinitePrime K)) :
      ∀ᶠ v in Filter.cofinite, (D.selectedOrder S x U v:ℤ) = 0 :=
    (D.selectedOrder_cofinite S x U).mono fun v hv => by rw [hv]; rfl
  rw [h,h,h,←orderProduct_add _ _ (hf _) (hf _)]
  refine orderProduct_mono _ _ (hf _) ((hf T).and (hf {a}) |>.mono fun v hv => by
    simp [hv.1,hv.2]) fun v => ?_
  by_cases hv : v ∈ S ∨ v ∈ T
  · simp [selectedOrder,hv]
    split <;> omega
  simp [selectedOrder,not_or.mp hv]

def correction (Y : ℝ) :=
  ∑ J ∈ band (D.activePrimes S x) (size D S x) Y, (3:ℝ)^J.card

def majorant (Y : ℝ) (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ) :=
  D.truncatedWeight S Y f x + correction D S x Y

theorem majorant_nonneg (Y : ℝ) (hY : 0 < Y)
    (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hf : ∀ T, 0 ≤ f x T ∧ f x T ≤ 1) : 0 ≤ majorant D S x Y f :=
  nonnegative _ _ Y hY (fun _ => Nat.cast_nonneg _) (fun _ _ h =>
    Nat.cast_le.mpr (D.selectedIdeal_norm_mono S x h)) (size_insert D S x) _ hf

theorem majorant_eq (Y : ℝ) (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (h : size D S x (D.activePrimes S x) ≤ Y) :
    majorant D S x Y f = f x (D.activePrimes S x) := by
  have hs (T : Finset (FinitePrime K)) (ht : T ∈ (D.activePrimes S x).powerset) :
      size D S x T ≤ Y := (Nat.cast_le.mpr (D.selectedIdeal_norm_mono S x
        (Finset.mem_powerset.mp ht))).trans h
  have hc : band (D.activePrimes S x) (size D S x) Y = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun J hj =>
      let hJ := Finset.mem_filter.mp hj
      (not_lt.mpr (hs J hJ.1)) hJ.2.1
  unfold size at hs
  rw [majorant,correction,hc,Finset.sum_empty,add_zero,truncatedWeight,
    Finset.filter_eq_self.mpr hs,recordDifference_exact]

end SelmerRank.HigherRecord
