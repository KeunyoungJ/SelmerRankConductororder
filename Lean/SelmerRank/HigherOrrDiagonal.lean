import SelmerRank.HigherUnipotent

/-! Continuous simple-root coordinates for the split diagonal.
The integral part is exactly the torus used by the counting bands. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent
variable {K : Type} [Field K] {n : ℕ}

def realTrace (s : ℕ) (x : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ j : Fin n, (traceFreeWeight s n i j : ℝ) * (∑ l : Fin n, if l.val < j.succ.val then x l else 0)

theorem real_trace_cast (s : ℕ) (x : Fin n → ℕ) (i : Fin (n+1)) :
    realTrace s (fun j => x j) i = (trace s x i : ℝ) := by
  simp [realTrace,HigherUnipotent.trace,traceFreeExponent,exponent]

theorem real_trace_add (s : ℕ) (x y : Fin n → ℝ) (i : Fin (n+1)) :
    realTrace s (x+y) i = realTrace s x i + realTrace s y i := by
  simp only [realTrace,Pi.add_apply,ite_add_zero,Finset.sum_add_distrib,mul_add]

theorem real_trace_sum (s : ℕ) (hs : n+1 ∣ s) (x : Fin n → ℝ) :
    ∑ i, realTrace s x i = 0 := by
  unfold realTrace
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [←Finset.sum_mul,←Int.cast_sum,traceFreeWeight_sum _ _ hs,Int.cast_zero,zero_mul]

def continuousTorus (v : InfinitePlace K) (s : ℕ) (x : Fin n → ℝ) : GL (Fin (n+1)) v.Completion :=
  diagonalGL (fun i => quarticArchReal v ((4:ℝ)^realTrace s x i))
    (fun _ => (map_ne_zero_iff _ (quarticArchReal v).injective).mpr (by positivity))

theorem continuous_torus_det (v : InfinitePlace K) (s : ℕ) (hs : n+1 ∣ s) (x : Fin n → ℝ) :
    GeneralLinearGroup.det (continuousTorus v s x) = 1 := by
  apply diagonalGL_det
  have hp (a : Finset (Fin (n+1))) :
      ∏ i ∈ a, (4:ℝ)^realTrace s x i = (4:ℝ)^(∑ i ∈ a, realTrace s x i) := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert i a hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,Real.rpow_add (by norm_num)]
  rw [←map_prod,hp,real_trace_sum s hs,Real.rpow_zero,map_one]

theorem continuous_torus_cast (v : InfinitePlace K) (s : ℕ) (x : Fin n → ℕ) :
    continuousTorus v s (fun j => x j) = torus v s x := by
  apply Units.ext
  simp [continuousTorus,torus,diagonalGL,power,real_trace_cast,Real.rpow_intCast]

theorem continuous_torus_mul (v : InfinitePlace K) (s : ℕ) (x y : Fin n → ℝ) :
    continuousTorus v s (x+y) = continuousTorus v s x * continuousTorus v s y := by
  apply Units.ext
  simp [continuousTorus,diagonalGL,diagonal_mul_diagonal,real_trace_add,Real.rpow_add (by norm_num : (0:ℝ)<4)]

theorem real_trace_floor (a : ℝ) (x : Fin n → ℝ) (hx : ∀ i, a ≤ x i) :
    ∃ (u : Fin n → ℕ) (y : Fin n → ℝ), x = y + (fun i => (u i : ℝ)) ∧
      ∀ i, y i ∈ Set.Icc (min a 0) 1 := by
  refine ⟨fun i => ⌊x i⌋₊,fun i => x i - ⌊x i⌋₊,by ext i; simp,fun i => ?_⟩
  dsimp only
  have h := Nat.lt_floor_add_one (x i)
  constructor
  · by_cases hi : 0 ≤ x i
    · exact (min_le_right _ _).trans (sub_nonneg.mpr (Nat.floor_le hi))
    · rw [Nat.floor_of_nonpos (le_of_not_ge hi),Nat.cast_zero,sub_zero]
      exact (min_le_left _ _).trans (hx i)
  · exact (sub_lt_iff_lt_add'.mpr h).le

end SelmerRank.HigherSiegel
