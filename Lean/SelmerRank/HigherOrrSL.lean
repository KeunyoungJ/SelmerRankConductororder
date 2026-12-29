import SelmerRank.HigherOrrUnitary

/-! Express the standard split diagonal in simple-root coordinates.
The scale is divisible by the block size for the later integral bands. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel CubicWeilFinite
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n s : ℕ}

theorem real_trace_difference (s : ℕ) (x : Fin n → ℝ) (i : Fin (n+1)) :
    realTrace s x i - realTrace s x 0 = s * (∑ j : Fin n, if j.val < i.val then x j else 0) := by
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    unfold realTrace
    rw [←Finset.sum_sub_distrib]
    simp_rw [←sub_mul]
    have h (j : Fin n) : (traceFreeWeight s n i.succ j : ℝ) - (traceFreeWeight s n 0 j : ℝ) =
        if j = i then (s:ℝ) else 0 := by
      simp [traceFreeWeight,eq_comm]
    simp_rw [h]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

theorem real_trace_succ (s : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    realTrace s x i.succ - realTrace s x i.castSucc = s*x i := by
  rw [←sub_sub_sub_cancel_right (realTrace s x i.succ) (realTrace s x i.castSucc) (realTrace s x 0),
    real_trace_difference,real_trace_difference,←mul_sub,←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : j.val ≠ i.val := fun he => hj (Fin.ext he)
    simp [show j.val < i.val+1 ↔ j.val < i.val by omega]
  · simp

theorem real_trace_coordinates (hs : 0 < s) (hd : n+1 ∣ s) (t : ℝ) (ht : 0 < t)
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (hprod : ∏ i, r i = 1)
    (hratio : ∀ i : Fin n, t ≤ r i.succ / r i.castSucc) :
    ∃ y : Fin n → ℝ, (∀ i, Real.log t / (s*Real.log 4) ≤ y i) ∧
      ∀ i, r i = (4:ℝ)^realTrace s y i := by
  let b := (s:ℝ)*Real.log 4
  have hb : 0 < b := mul_pos (by exact_mod_cast hs) (Real.log_pos (by norm_num))
  let y (i : Fin n) := Real.log (r i.succ/r i.castSucc)/b
  refine ⟨y,fun i => div_le_div_of_nonneg_right (Real.log_le_log ht (hratio i)) hb.le,?_⟩
  let z (i : Fin (n+1)) := Real.log (r i) - Real.log 4 * realTrace s y i
  have hz (i : Fin n) : z i.succ = z i.castSucc := by
    have h : b*y i = Real.log (r i.succ) - Real.log (r i.castSucc) := by
      rw [show y i = _ from rfl,mul_div_cancel₀ _ hb.ne',Real.log_div (hr _).ne' (hr _).ne']
    unfold b at h
    unfold z
    nlinarith [congrArg (Real.log 4 * ·) (real_trace_succ s y i)]
  have he (i : Fin (n+1)) : z i = z 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz i).trans ih
  have hsum : ∑ i, z i = 0 := by
    unfold z
    rw [Finset.sum_sub_distrib,←Real.log_prod (fun i _ => (hr i).ne'),hprod,Real.log_one,
      ←Finset.mul_sum,real_trace_sum _ hd,mul_zero,sub_zero]
  simp_rw [he] at hsum
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hzero : z 0 = 0 := (mul_eq_zero.mp hsum).resolve_left (by positivity)
  intro i
  have h := sub_eq_zero.mp ((he i).trans hzero)
  rw [Real.rpow_def_of_pos (by norm_num),←h,Real.exp_log (hr i)]


theorem orr_integral_arrow (g : SpecialLinearGroup (Fin (n+1)) (𝓞 K)) :
    Arrow 1 1 (SpecialLinearGroup.mapGL K g) := by
  have hm (u : SpecialLinearGroup (Fin (n+1)) (𝓞 K)) : Maps 1 1 (SpecialLinearGroup.mapGL K u) := by
    intro i j
    change _ ∈ ((1:IdealUnit K)/1).val
    rw [div_one,Units.val_one,FractionalIdeal.mem_one_iff]
    exact ⟨u.val i j,rfl⟩
  exact ⟨hm g,by rw [←map_inv]; exact hm _⟩

def orrDiagonal (v : InfinitePlace K) (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) :
    GL (Fin (n+1)) v.Completion :=
  HigherUnipotent.diagonalGL (fun i => quarticArchReal v (r i))
    (fun i => (map_ne_zero_iff _ (quarticArchReal v).injective).mpr (hr i).ne')

/-- Published reduction theorem for the restriction of scalars of
SL over a number field. The Siegel triple uses the lower parabolic,
the common positive split diagonal and the standard maximal compact.
See Orr, Height bounds and the Siegel property, ANT 12 (2018),
§2B and §2D, Theorem 2.2, pp. 459–461. -/
def OrrSL (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∃ (D : Finset (GL (Fin (n+1)) K)) (Ω : Set (ArchBlock K n)) (t : ℝ),
    0 < t ∧ IsCompact Ω ∧ (∀ d ∈ D, GeneralLinearGroup.det d = 1) ∧
    (∀ w ∈ Ω, ∀ v, w v ∈ lowerGroup _ _ ∧ GeneralLinearGroup.det (w v) = 1) ∧
    ∀ x : ArchBlock K n, (∀ v, GeneralLinearGroup.det (x v) = 1) →
      ∃ γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K), ∃ d ∈ D, ∃ w ∈ Ω,
        ∃ (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i), (∏ i, r i = 1) ∧
        (∀ i : Fin n, t ≤ r i.succ / r i.castSucc) ∧
        ∃ c : ArchBlock K n, (∀ v, c v ∈ orrUnitaryGroup v (n+1) ∧ GeneralLinearGroup.det (c v) = 1) ∧
          x = blockMap K n (SpecialLinearGroup.mapGL K γ) *
            (blockMap K n d * (w * (fun v => orrDiagonal v r hr) * c))

theorem orr_single_of_sl (h : OrrSL K n) (hs : 0 < s) (hd : n+1 ∣ s) :
    OrrSingle K n s := by
  obtain ⟨D,Ω,t,ht,hΩ,hD,hw,h⟩ := h
  refine ⟨⟨D,Ω,fun v => orrUnitaryGroup v (n+1),Real.log t/(s*Real.log 4),
    hΩ,fun x hx v => (hw x hx v).1,fun x hx v => (hw x hx v).2,
    fun v => orr_unitary_compact v _,fun v => orr_phase_mem v _,
    fun v => orr_unitary_norm v _,hD,?_⟩⟩
  intro x hx
  obtain ⟨γ,d,hd',w,hw',r,hr,hprod,hratio,c,hc,he⟩ := h x hx
  obtain ⟨y,hy,he'⟩ := real_trace_coordinates hs hd t ht r hr hprod hratio
  refine ⟨_,orr_integral_arrow γ,SpecialLinearGroup.det_mapGL (S:=K) γ,d,hd',w,hw',y,hy,c,
    fun v => (hc v).1,fun v => (hc v).2,?_⟩
  have hdiag : (fun v : InfinitePlace K => orrDiagonal v r hr) = fun v : InfinitePlace K => continuousTorus v s y := by
    funext v
    apply Units.ext
    simp only [orrDiagonal,continuousTorus,HigherUnipotent.diagonalGL,he']
  rw [←hdiag]
  exact he

end SelmerRank.HigherRecord
