import SelmerRank.HigherWeilDiscrete
import SelmerRank.CubicSiegelArch
import SelmerRank.TraceFreeTorusWeights

/-! Unipotent matrices and separated coordinate grids in the real
restriction of scalars. The row order controls the noncommuting terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField NumberField.InfinitePlace
open scoped Classical MatrixGroups NumberField BigOperators
namespace SelmerRank.HigherUnipotent
open CubicSiegel
variable {K : Type} [Field K] [NumberField K] {F : Type} [Field F] {n : ℕ}

def lower (x : Fin n → Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j < i then x i j else if i = j then 1 else 0

theorem det_lower (x : Fin n → Fin n → F) : (lower x).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [lower]
  · intro i j h
    change i < j at h
    simp [lower,not_lt.mpr h.le,h.ne]

def unit (x : Fin n → Fin n → F) : GL (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero (lower x) ((det_lower x).trans_ne one_ne_zero)

theorem det_unit (x : Fin n → Fin n → F) : GeneralLinearGroup.det (unit x) = 1 :=
  Units.ext (det_lower x)

theorem unit_continuous [TopologicalSpace F] [IsTopologicalRing F]
    {X : Type} [TopologicalSpace X] (f : X → Fin n → Fin n → F)
    (h : ∀ i j, Continuous (fun x => f x i j)) :
    Continuous (fun x => unit (f x)) := by
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun x => lower (f x)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    dsimp only [lower,of_apply]
    split_ifs
    · exact h i j
    · exact continuous_const
    · exact continuous_const
  refine ⟨hc,?_⟩
  have he (x : X) : (unit (f x))⁻¹.val = (lower (f x)).adjugate := by
    rw [GeneralLinearGroup.coe_inv]
    change (lower (f x))⁻¹ = _
    rw [Matrix.inv_def,det_lower,Ring.inverse_one,one_smul]
  simp_rw [he]
  exact hc.matrix_adjugate

theorem relative (x y : Fin n → Fin n → F) (i j : Fin n)
    (h : ∀ l < i, ∀ k < l, x l k = y l k) (hj : j < i) :
    ((unit x)⁻¹ * unit y).val i j = y i j - x i j := by
  let W := ((unit x)⁻¹ * unit y).val
  have hw : lower x * W = lower y := by
    change (unit x * ((unit x)⁻¹ * unit y)).val = (unit y).val
    rw [mul_inv_cancel_left]
  have he (r : Fin n) (hr : r < i) : ∀ l, W r l = (1 : Matrix (Fin n) (Fin n) F) r l := by
    induction r using WellFoundedLT.induction with
    | ind r ih =>
      intro l
      have hrow (z : Fin n) : lower y r z = lower x r z := by
        by_cases hz : z < r
        · simp [lower,hz,h r hr z hz]
        · simp [lower,hz]
      have h' := congrFun (congrFun hw r) l
      rw [hrow,mul_apply] at h'
      conv_rhs at h' => rw [←mul_one (lower x),mul_apply]
      have e := Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
        (f:=fun a => lower x r a * W a l - lower x r a * (1 : Matrix (Fin n) (Fin n) F) a l)
        (by
          intro a _ ha
          rcases lt_or_gt_of_ne ha with h₁|h₁
          · rw [ih a h₁ (h₁.trans hr),sub_self]
          · simp [lower,not_lt.mpr h₁.le,h₁.ne])
      rw [Finset.sum_sub_distrib,h',sub_self] at e
      exact mul_left_cancel₀ (by simp [lower] : lower x r r ≠ 0) (sub_eq_zero.mp e.symm)
  have hh := congrFun (congrFun hw i) j
  rw [mul_apply] at hh
  have hl : (∑ a, lower x i a * W a j) = W i j + x i j := by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h₁ : lower x i i = 1 := by simp [lower]
    rw [h₁,one_mul]
    congr 1
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hj.ne,Finset.mem_univ j⟩)]
    · rw [he j hj,one_apply_eq,mul_one]
      simp [lower,hj]
    · intro l hl hn
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hl).1 with h₁|h₁
      · rw [he l h₁,one_apply_ne hn,mul_zero]
      · simp [lower,not_lt.mpr h₁.le,h₁.ne]
  rw [hl,show lower y i j = y i j by simp [lower,hj]] at hh
  exact eq_sub_of_add_eq hh

def diagonalGL (s : Fin n → F) (hs : ∀ i, s i ≠ 0) : GL (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal s)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hs i)

theorem diagonalGL_det (s : Fin n → F) (hs : ∀ i, s i ≠ 0) (h : ∏ i, s i = 1) :
    GeneralLinearGroup.det (diagonalGL s hs) = 1 :=
  Units.ext (det_diagonal.trans h)

theorem contraction (s : Fin n → F) (hs : ∀ i, s i ≠ 0)
    (x y : Fin n → Fin n → F) (h : ∀ i j, j < i → s i * y i j = x i j * s j) :
    (diagonalGL s hs)⁻¹ * unit x * diagonalGL s hs = unit y := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply Units.ext
  change lower x * diagonal s = diagonal s * lower y
  apply Matrix.ext
  intro i j
  rw [mul_diagonal,diagonal_mul]
  by_cases hj : j < i
  · simpa [lower,hj] using (h i j hj).symm
  · by_cases e : i = j
    · subst j; simp [lower]
    · simp [lower,hj,e]

def exponent (l : Fin n → ℕ) (i : Fin (n+1)) := ∑ j : Fin n, if j.val < i.val then l j else 0

theorem exponent_mono (l : Fin n → ℕ) {i j : Fin (n+1)} (h : j ≤ i) : exponent l j ≤ exponent l i := by
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k.val < j.val
  · simp [hk,lt_of_lt_of_le hk h]
  · simp [hk]

theorem exponent_succ (l : Fin n → ℕ) (i : Fin n) :
    exponent l i.succ = exponent l i.castSucc + l i := by
  unfold exponent
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),←Finset.add_sum_erase _ (fun j => if j.val < i.castSucc.val then l j else 0) (Finset.mem_univ i)]
  simp only [Fin.val_succ,Fin.val_castSucc,lt_add_one,ite_true,lt_self_iff_false,ite_false,
    zero_add,add_comm (l i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  have hh : j.val ≠ i.val := fun he => h (Fin.ext he)
  by_cases hj : j.val < i.val <;> simp [hj,show j.val < i.val + 1 ↔ j.val < i.val by omega]

def trace (scale : ℕ) (l : Fin n → ℕ) : Fin (n+1) → ℤ :=
  traceFreeExponent scale n (fun i => (exponent l i.succ : ℤ))

theorem trace_diff (scale : ℕ) (l : Fin n → ℕ) (i j : Fin (n+1)) :
    trace scale l i - trace scale l j = (scale:ℤ) * ((exponent l i:ℤ) - exponent l j) := by
  have h (a : Fin (n+1)) : trace scale l a - trace scale l 0 = (scale:ℤ) * (exponent l a:ℤ) := by
    cases a using Fin.cases with
    | zero => simp [exponent]
    | succ a => exact traceFreeExponent_difference _ _ _ a
  rw [←sub_sub_sub_cancel_right (trace scale l i) (trace scale l j) (trace scale l 0),h,h,mul_sub]

def power (v : InfinitePlace K) (l : ℤ) := quarticArchReal v ((4:ℝ)^l)

omit [NumberField K] in
theorem power_ne (v : InfinitePlace K) (l : ℤ) : power v l ≠ 0 :=
  (map_ne_zero_iff _ (quarticArchReal v).injective).mpr (by positivity)

def torus (v : InfinitePlace K) (scale : ℕ) (l : Fin n → ℕ) :=
  diagonalGL (fun i => power v (trace scale l i)) (fun _ => power_ne _ _)

omit [NumberField K] in
theorem torus_det (v : InfinitePlace K) (scale : ℕ) (hs : n+1 ∣ scale) (l : Fin n → ℕ) :
    GeneralLinearGroup.det (torus v scale l) = 1 := by
  apply diagonalGL_det
  unfold power
  have hp (s : Finset (Fin (n+1))) : ∏ i ∈ s, (4:ℝ) ^ trace scale l i = (4:ℝ) ^ (∑ i ∈ s, trace scale l i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ (by norm_num)]
  rw [←map_prod,hp,trace,traceFreeExponent_sum _ _ hs,zpow_zero,map_one]

theorem torus_contract (v : InfinitePlace K) (scale : ℕ) (l : Fin n → ℕ)
    (x : Fin (n+1) → Fin (n+1) → RealCoords K) :
    (torus v scale l)⁻¹ * unit (fun i j => lift v (x i j)) * torus v scale l =
      unit (fun i j => lift v ((4:ℝ)⁻¹^(scale*(exponent l i - exponent l j)) • x i j)) := by
  apply contraction
  intro i j hj
  rw [lift_smul,←mul_assoc,mul_comm (lift v _)]
  congr 1
  unfold power
  rw [←map_mul,inv_pow,←zpow_natCast,←_root_.zpow_neg,←zpow_add₀ (by norm_num)]
  congr 2
  have he := trace_diff scale l i j
  rw [Nat.cast_mul,Nat.cast_sub (exponent_mono l hj.le)]
  linarith

variable {m k : ℕ} [NeZero m] [NeZero n]
abbrev Ker (F : Type) [Field F] (m n k : ℕ) := (matrixDetPair (F:=F) m n k).ker

def make (S : GL (Fin m) F) (T : GL (Fin n) F)
    (hS : GeneralLinearGroup.det S = 1) (hT : GeneralLinearGroup.det T = 1) :
    Ker F m n k := ⟨(S,T),by
      change GeneralLinearGroup.det S ^ k * GeneralLinearGroup.det T = 1
      rw [hS,hT,one_pow,one_mul]⟩

def pair (x : Fin m → Fin m → F) (y : Fin n → Fin n → F) : Ker F m n k :=
  make (unit x) (unit y) (det_unit x) (det_unit y)

def block (X : Fin m → Fin m → RealCoords K) (Y : Fin n → Fin n → RealCoords K)
    (v : InfinitePlace K) : Ker v.Completion m n k :=
  pair (fun i j => lift v (X i j)) (fun i j => lift v (Y i j))

omit [NeZero m] [NeZero n] in
theorem block_continuous {A : Type} [TopologicalSpace A]
    (X : A → Fin m → Fin m → RealCoords K) (Y : A → Fin n → Fin n → RealCoords K)
    (hx : ∀ i j, Continuous (fun t => X t i j)) (hy : ∀ i j, Continuous (fun t => Y t i j))
    (v : InfinitePlace K) :
    Continuous (fun t => block (k:=k) (X t) (Y t) v) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact unit_continuous (fun t i j => lift v (X t i j)) (fun i j => (lift_continuous v).comp (hx i j))
  · exact unit_continuous (fun t i j => lift v (Y t i j)) (fun i j => (lift_continuous v).comp (hy i j))

theorem relative_head {d : ℕ} [NeZero d] (a b : Fin d → Fin d → F) :
    ((unit a)⁻¹ * unit b).val 0 0 = 1 := by
  let V := (unit a)⁻¹ * unit b
  have e : lower a * V.val = lower b := by
    change (unit a * V).val = (unit b).val
    simp [V]
  have hh := congrFun (congrFun e 0) 0
  change V.val 0 0 = 1
  simpa [mul_apply,lower,show ∀ i : Fin d, ¬ i < 0 from fun i => by exact not_lt.mpr (Fin.zero_le i)] using hh

theorem first_entry (x u : Fin m → Fin m → F) (y w : Fin n → Fin n → F) (i j : Fin m)
    (h : ∀ l < i, ∀ a < l, x l a = u l a) (hj : j < i) :
    let z := (pair (k:=k) x y)⁻¹ * pair u w
    HigherWeilDiscrete.entries z.val.1 z.val.2 (.inl (i,j)) = u i j - x i j := by
  change ((unit x)⁻¹ * unit u).val i j * ((unit y)⁻¹ * unit w).val 0 0 *
    ((unit y)⁻¹ * unit w).val 0 0 = _
  rw [relative_head,mul_one,mul_one,relative _ _ _ _ h hj]

theorem second_entry (x u : Fin m → Fin m → F) (y w : Fin n → Fin n → F) (i j : Fin n)
    (h : ∀ l < i, ∀ a < l, y l a = w l a) (hj : j < i) :
    let z := (pair (k:=k) x y)⁻¹ * pair u w
    HigherWeilDiscrete.entries z.val.1 z.val.2 (.inr (i,j)) = w i j - y i j := by
  change ((unit x)⁻¹ * unit u).val 0 0 * ((unit y)⁻¹ * unit w).val 0 0 *
    ((unit y)⁻¹ * unit w).val i j = _
  rw [relative_head,relative_head,one_mul,one_mul,relative _ _ _ _ h hj]

theorem lift_pack (x : RealCoords K) :
    coords K (InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => lift v x)) = x := by
  suffices h : InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => lift v x) = (coords K).symm x by
    rw [h,(coords K).apply_symm_apply]
  apply Prod.ext
  · funext v
    change Completion.extensionEmbeddingOfIsReal v.property (lift v.val x)=_
    rw [lift,QuarticPoint.archCompletionOfMixed,dite_eq_left v.property]
    exact (Completion.ringEquivRealOfIsReal v.property).apply_symm_apply _
  · funext v
    change Completion.extensionEmbedding v.val (lift v.val x)=_
    rw [lift,QuarticPoint.archCompletionOfMixed,dite_eq_right (not_isReal_iff_isComplex.mpr v.property)]
    exact (Completion.ringEquivComplexOfIsComplex v.property).apply_symm_apply _

end SelmerRank.HigherUnipotent
