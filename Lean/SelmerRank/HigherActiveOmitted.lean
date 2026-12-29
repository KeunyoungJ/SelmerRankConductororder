import SelmerRank.HigherActiveCore
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {J I : Type} [Fintype J]
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (a : J → ℝ)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ))



variable {R : Type} [Group R] [MulAction R (Fin (n+1) → K)]

def badWindow (Y : ℝ) (x : I → Fin (n+1) → K) (z : GlobalTwistedVectors (twist t)) :=
  let y := globalRecord t z
  let U := D.activePrimes S y
  (∃ j, embedding z.val ∈ B j) ∧
    (Y < size D S y U ∨ localProduct S w y U ≠ 0 ∧
      (∃ j, embedding z.val ∈ A j (labels D c y (S ∪ U))) ∧
      ¬∃ i, z.val ∈ MulAction.orbit R (x i))

theorem missed_nonneg (ha : ∀ j, 0 ≤ a j) (hw : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (x : I → Fin (n+1) → K) (T : Finset (GlobalTwistedVectors (twist t))) :
    0 ≤ missedWeight (R:=R) D S c t w a A x T := by
  apply Finset.sum_nonneg
  intro z _
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (by
      dsimp only [activeWeight]
      exact mul_nonneg (product_range S w hw _ _).1 (by split <;> simp))

theorem missed_bound (ha : ∀ j, 0 ≤ a j) (hw : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (hA : ∀ j l, A j l ⊆ B j) (Y : ℝ)
    (x : I → Fin (n+1) → K) (T : Finset (GlobalTwistedVectors (twist t))) :
    missedWeight (R:=R) D S c t w a A x T +
      (∑ z ∈ T, ∑ j, a j * largeWeight D S t Y (B j) z) ≤
      (2 * ∑ j, a j) * ((T.filter (badWindow (R:=R) D S c t w A B Y x)).card:ℝ) := by
  unfold missedWeight
  rw [←Finset.sum_add_distrib,mul_comm _ ((T.filter _).card:ℝ),← nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : badWindow (R:=R) D S c t w A B Y x z
  · rw [ite_eq_left h,two_mul]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
    · split
      · exact Finset.sum_nonneg fun j _ => ha j
      · refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [activeWeight]
        refine (mul_le_mul_of_nonneg_left ?_ (ha j)).trans_eq (mul_one _)
        split
        · rw [mul_one]
          exact (product_range S w hw _ _).2
        · rw [mul_zero]
          exact zero_le_one
    · refine (mul_le_mul_of_nonneg_left ?_ (ha j)).trans_eq (mul_one _)
      unfold largeWeight
      split <;> simp
  · rw [ite_eq_right h]
    have hlarge (j : J) : largeWeight D S t Y (B j) z = 0 := by
      exact ite_eq_right (fun he => h ⟨⟨j,he.1⟩,Or.inl he.2⟩)
    simp only [hlarge,mul_zero,Finset.sum_const_zero,add_zero]
    split
    · exact le_rfl
    · rename_i ho
      apply le_of_eq
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [activeWeight]
      split
      · rename_i hj
        have he : localProduct S w (globalRecord t z) (D.activePrimes S (globalRecord t z)) = 0 :=
          by_contra fun hn => h ⟨⟨j,hA j _ hj⟩,Or.inr ⟨hn,⟨j,hj⟩,ho⟩⟩
        rw [he,zero_mul,mul_zero]
      · rw [mul_zero,mul_zero]

def badCount (Y : ℝ) (x : I → Fin (n+1) → K) (T : Finset (GlobalTwistedVectors (twist t))) :=
  (2 * ∑ j, a j) * ((T.filter (badWindow (R:=R) D S c t w A B Y x)).card:ℝ)

theorem bad_count_nonneg (ha : ∀ j, 0 ≤ a j) (Y : ℝ) (x : I → Fin (n+1) → K)
    (T : Finset (GlobalTwistedVectors (twist t))) :
    0 ≤ badCount (R:=R) D S c t w a A B Y x T :=
  mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ha j)) (Nat.cast_nonneg _)

theorem bad_count_sum (ha : ∀ j, 0 ≤ a j) (Y : ℝ) (x : I → Fin (n+1) → K)
    (T : Finset (GlobalTwistedVectors (twist t))) (L : J → GlobalTwistedVectors (twist t) → ℝ)
    (hL : ∀ j z, 0 ≤ L j z)
    (h : ∀ z ∈ T, badWindow (R:=R) D S c t w A B Y x z → ∃ j, 1 ≤ L j z) :
    badCount (R:=R) D S c t w a A B Y x T ≤ (2 * ∑ j, a j) * (∑ j, ∑ z ∈ T, L j z) := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ha j))
  rw [Finset.sum_comm,←Finset.sum_boole]
  refine Finset.sum_le_sum fun z hz => ?_
  split
  · rename_i hb
    obtain ⟨j,hj⟩ := h z hz hb
    exact hj.trans (Finset.single_le_sum (fun i _ => hL i z) (Finset.mem_univ j))
  · exact Finset.sum_nonneg fun j _ => hL j z

theorem bad_count_eq (Y : ℝ) (x : I → Fin (n+1) → K)
    (T T' : Finset (GlobalTwistedVectors (twist t)))
    (hT : ∀ z j, embedding z.val ∈ B j → z ∈ T)
    (hT' : ∀ z j, embedding z.val ∈ B j → z ∈ T') :
    badCount (R:=R) D S c t w a A B Y x T = badCount (R:=R) D S c t w a A B Y x T' := by
  have he : T.filter (badWindow (R:=R) D S c t w A B Y x) =
      T'.filter (badWindow (R:=R) D S c t w A B Y x) := by
    ext z
    rw [Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun h => ⟨hT' z _ h.2.1.choose_spec,h.2⟩,fun h => ⟨hT z _ h.2.1.choose_spec,h.2⟩⟩
  rw [badCount,badCount,he]

end SelmerRank.HigherRecord
