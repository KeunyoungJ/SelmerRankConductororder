import SelmerRank.GraphFiniteCharts

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal.Graph

variable {K : Type} [Field K] [NumberField K]

theorem tupleNorm_cofinite {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    ∀ᶠ v : FinitePlace K in cofinite, tupleNorm v.val x = 1 := by
  have hall : ∀ᶠ v : FinitePlace K in cofinite, ∀ i, x i ≠ 0 → v (x i) = 1 := by
    rw [eventually_all]
    intro i
    by_cases hi : x i = 0
    · exact .of_forall (by simp [hi])
    · apply eventually_cofinite.mpr
      simpa [hi,Function.HasFiniteMulSupport,Function.mulSupport]
        using FinitePlace.hasFiniteMulSupport hi
  filter_upwards [hall] with v hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let : Nonempty ι := ⟨i⟩
  apply le_antisymm
  · apply ciSup_le
    intro j
    by_cases hj : x j = 0
    · simp [hj]
    · exact (hv j hj).le
  · have hh := le_ciSup (Finite.bddAbove_range (fun j => v (x j))) i
    rwa [hv i hi] at hh

/-- Sum over all infinite places and a finite set of finite places,
using the relative height normalization. -/
def placeSum (T : Finset (FinitePlace K)) (f : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult:ℝ)*f v.val) + ∑ v ∈ T, f v.val

theorem placeSum_add (T : Finset (FinitePlace K)) (f g : AbsoluteValue K ℝ → ℝ) :
    placeSum T (fun v => f v+g v) = placeSum T f + placeSum T g := by
  simp [placeSum,mul_add,Finset.sum_add_distrib]; ring

theorem placeSum_sub (T : Finset (FinitePlace K)) (f g : AbsoluteValue K ℝ → ℝ) :
    placeSum T (fun v => f v-g v) = placeSum T f - placeSum T g := by
  simp [placeSum,mul_sub,Finset.sum_sub_distrib]; ring

theorem placeSum_mul (T : Finset (FinitePlace K)) (c : ℝ) (f : AbsoluteValue K ℝ → ℝ) :
    placeSum T (fun v => c*f v) = c*placeSum T f := by
  unfold placeSum
  simp_rw [mul_left_comm (_ : ℝ) c]
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_add]

theorem placeSum_sum {ι : Type} [Fintype ι] (T : Finset (FinitePlace K))
    (f : ι → AbsoluteValue K ℝ → ℝ) :
    placeSum T (fun v => ∑ i, f i v) = ∑ i, placeSum T (f i) := by
  simp only [placeSum,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := T) (t := Finset.univ)]

theorem logHeight_eq_placeSum {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v ∉ T, tupleNorm v.val x = 1) :
    Height.logHeight x = placeSum T (fun a => Real.log (tupleNorm a x)) := by
  rw [Height.logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hx]
  change Real.log ((∏ v : InfinitePlace K, tupleNorm v.val x ^ v.mult) *
      ∏ᶠ v : FinitePlace K, tupleNorm v.val x) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) (by
    intro v hv
    exact (by_contra fun h => hv (hT v h)))]
  have ha : ∀ v : InfinitePlace K, 0 < tupleNorm v.val x := fun v => tupleNorm_pos v.val hx
  have hf : ∀ v : FinitePlace K, 0 < tupleNorm v.val x := fun v => tupleNorm_pos v.val hx
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (ha v).ne'))
    (Finset.prod_ne_zero_iff.mpr (fun v _ => (hf v).ne')),
    Real.log_prod (fun v _ => pow_ne_zero _ (ha v).ne'),Real.log_prod (fun v _ => (hf v).ne')]
  simp [placeSum,Real.log_pow]

omit [NumberField K] in
private theorem tupleNorm_pair (a : AbsoluteValue K ℝ) (u : K) :
    tupleNorm a ![u,1] = projectiveNormFactor a u := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i <;> simp [projectiveNormFactor]
  · apply max_le
    · exact le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => a (![u,1] i))) 0
    · simpa using le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => a (![u,1] i))) 1

theorem logHeight₁_eq_placeSum (u : K) (T : Finset (FinitePlace K))
    (hT : ∀ v ∉ T, projectiveNormFactor v.val u = 1) :
    Height.logHeight₁ u = placeSum T (fun a => Real.log (projectiveNormFactor a u)) := by
  rw [Height.logHeight₁_eq_logHeight,logHeight_eq_placeSum (by simp : ![u,1] ≠ 0) T]
  · simp only [tupleNorm_pair]
  · simpa only [tupleNorm_pair] using hT

variable {n : ℕ} [NeZero n]

def graphBaseHeight (x : Fin n → K) : ℝ := ∑ i, Height.logHeight₁ (x i)

def graphExceptionalHeight (x : Fin n → K) : ℝ :=
  Height.logHeight (lines x x) + Height.logHeight (lines x 1) +
    Height.logHeight (lines x (fun i => x i-1)) - (2*graphBaseHeight x + Height.logHeight (minors x))

def graphLogHeight (x : Fin n → K) : ℝ :=
  graphBaseHeight x + ((n:ℝ)-2)*graphExceptionalHeight x

omit [NumberField K] [NeZero n] in
theorem lines_ne_zero (x u : Fin n → K) (hu : ∃ i, u i ≠ 0) : lines x u ≠ 0 := by
  obtain ⟨i,hi⟩ := hu
  intro h
  have he := congrFun h (i,fun _ => false)
  exact hi (by simpa [lines,Conductor.Diagonal.sections] using he)

omit [NumberField K] [NeZero n] in
theorem minors_ne_zero (x : Fin n → K) (hx : ∃ i j, x i ≠ x j) : minors x ≠ 0 := by
  obtain ⟨i,j,hij⟩ := hx
  intro h
  have he := congrFun h ((i,j),fun _ => false)
  exact hij (sub_eq_zero.mp (by simpa [minors,Conductor.Diagonal.sections] using he))

theorem graphExceptionalHeight_eq_placeSum (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hne : ∃ i j, x i ≠ x j)
    (v₀ : FinitePlace K) :
    ∃ T : Finset (FinitePlace K), v₀ ∈ T ∧
      graphExceptionalHeight x = placeSum T (fun a => Real.log (localExceptionalFactor a x)) := by
  have h0 := lines_ne_zero x x ⟨0,(hx 0).1⟩
  have hinf := lines_ne_zero x 1 ⟨0,one_ne_zero⟩
  have h1 := lines_ne_zero x (fun i => x i-1) ⟨0,sub_ne_zero.mpr (hx 0).2⟩
  have hm := minors_ne_zero x hne
  have hbase : ∀ᶠ v : FinitePlace K in cofinite, ∀ i, projectiveNormFactor v.val (x i) = 1 := by
    rw [eventually_all]
    intro i
    simpa only [tupleNorm_pair] using tupleNorm_cofinite (by simp : ![x i,1] ≠ 0)
  have hall : ∀ᶠ v : FinitePlace K in cofinite,
      (∀ i, projectiveNormFactor v.val (x i) = 1) ∧
      tupleNorm v.val (lines x x) = 1 ∧ tupleNorm v.val (lines x 1) = 1 ∧
      tupleNorm v.val (lines x (fun i => x i-1)) = 1 ∧ tupleNorm v.val (minors x) = 1 := by
    filter_upwards [hbase,tupleNorm_cofinite h0,tupleNorm_cofinite hinf,tupleNorm_cofinite h1,
      tupleNorm_cofinite hm] with v hv h₀ hi h₁ hₘ
    exact ⟨hv,h₀,hi,h₁,hₘ⟩
  let S := (eventually_cofinite.mp hall).toFinset
  let T := insert v₀ S
  have hT (v : FinitePlace K) (hv : v ∉ T) := not_not.mp
    (fun h => hv (Finset.mem_insert_of_mem ((eventually_cofinite.mp hall).mem_toFinset.mpr h)))
  refine ⟨T,Finset.mem_insert_self _ _,?_⟩
  have hb : graphBaseHeight x = placeSum T (fun a => Real.log (productNorm a x)) := by
    unfold graphBaseHeight
    have he (i : Fin n) := logHeight₁_eq_placeSum (x i) T (fun v hv => (hT v hv).1 i)
    simp_rw [he,← placeSum_sum]
    congr 1
    funext a
    rw [productNorm,Real.log_prod (fun i _ => (projectiveNormFactor_pos a (x i)).ne')]
  rw [graphExceptionalHeight,hb,logHeight_eq_placeSum h0 T (fun v hv => (hT v hv).2.1),
    logHeight_eq_placeSum hinf T (fun v hv => (hT v hv).2.2.1),
    logHeight_eq_placeSum h1 T (fun v hv => (hT v hv).2.2.2.1),
    logHeight_eq_placeSum hm T (fun v hv => (hT v hv).2.2.2.2),
    ← placeSum_mul,← placeSum_add,← placeSum_add,← placeSum_add,← placeSum_sub]
  congr 1
  funext a
  rw [directions_norm_relation a x hne,Real.log_div
    (mul_ne_zero (mul_ne_zero (tupleNorm_pos _ h0).ne' (tupleNorm_pos _ hinf).ne') (tupleNorm_pos _ h1).ne')
    (mul_ne_zero (pow_ne_zero _ (productNorm_pos _ _).ne') (tupleNorm_pos _ hm).ne'),
    Real.log_mul (mul_ne_zero (tupleNorm_pos _ h0).ne' (tupleNorm_pos _ hinf).ne') (tupleNorm_pos _ h1).ne',
    Real.log_mul (tupleNorm_pos _ h0).ne' (tupleNorm_pos _ hinf).ne',
    Real.log_mul (pow_ne_zero _ (productNorm_pos _ _).ne') (tupleNorm_pos _ hm).ne',Real.log_pow]
  ring

theorem graphExceptionalHeight_lower (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hne : ∃ i j, x i ≠ x j)
    (v₀ : FinitePlace K) :
    Real.log (localExceptionalFactor v₀.val x) -
      (Module.finrank ℚ K : ℝ)*Real.log 4 ≤ graphExceptionalHeight x := by
  obtain ⟨T,hT,h⟩ := graphExceptionalHeight_eq_placeSum x hx hne v₀
  rw [h,placeSum]
  have hf (v : FinitePlace K) : 0 ≤ Real.log (localExceptionalFactor v.val x) :=
    Real.log_nonneg (exceptionalFactor_nonarch_ge v.val (fun a b => v.add_le a b) x hx hne)
  have hs := Finset.single_le_sum (fun v (_ : v ∈ T) => hf v) hT
  have ha (v : InfinitePlace K) :
      -Real.log 4 ≤ Real.log (localExceptionalFactor v.val x) := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) (exceptionalFactor_arch_ge v.val x hx hne)
    simpa [one_div,Real.log_inv] using hh
  have hh : - (Module.finrank ℚ K:ℝ)*Real.log 4 ≤
      ∑ v : InfinitePlace K, (v.mult:ℝ)*Real.log (localExceptionalFactor v.val x) := by
    calc
      _ = ∑ v : InfinitePlace K, (v.mult:ℝ)*(-Real.log 4) := by
        rw [← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
        ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ha v) (Nat.cast_nonneg _)
  linarith

end SelmerRank
