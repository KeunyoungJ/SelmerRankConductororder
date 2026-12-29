import SelmerRank.HigherOrrInput

/-! The residual continuous diagonal is absorbed into a bounded
lower triangular set before projection to the determinant quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups Pointwise
namespace SelmerRank.HigherSiegel
open HigherUnipotent CubicWeilFinite
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n s : ℕ}

omit [NumberField K] in
theorem continuous_torus_continuous (v : InfinitePlace K) (s : ℕ) :
    Continuous (continuousTorus (n:=n) v s) := by
  have h (i : Fin (n+1)) : Continuous (fun x : Fin n → ℝ =>
      quarticArchReal v ((4:ℝ)^realTrace s x i)) := by
    apply (quarticArchReal_isometry v).continuous.comp
    apply continuous_const.rpow
    · unfold realTrace
      apply continuous_finsetSum
      intro j _
      apply continuous_const.mul
      apply continuous_finsetSum
      intro l _
      by_cases hl : l.val < j.succ.val
      · simp only [hl,ite_true]
        exact continuous_apply l
      · simp only [hl,ite_false]
        exact continuous_const
    · exact fun _ => Or.inl (by norm_num)
  have hc : Continuous (fun x : Fin n → ℝ => (continuousTorus v s x).val) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun x => Matrix.diagonal _ i j)
    by_cases he : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact h i
    · simp only [diagonal_apply_ne _ he]
      exact continuous_const
  apply Units.continuous_iff.mpr
  refine ⟨hc,?_⟩
  simp_rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
  exact (hc.matrix_det.inv₀ (fun x => (continuousTorus v s x).det_ne_zero)).smul hc.matrix_adjugate

def residualBox (O : OrrBlock K n s) : Set (ArchBlock K n) :=
  O.Ω * (fun x : Fin n → ℝ => fun v : InfinitePlace K => continuousTorus v s x) ''
    (Set.pi Set.univ (fun _ : Fin n => Set.Icc (min O.a 0) 1))

theorem residual_compact (O : OrrBlock K n s) : IsCompact (residualBox O) := by
  exact O.compact.mul ((isCompact_univ_pi fun _ => isCompact_Icc).image
    (continuous_pi fun v => continuous_torus_continuous v s))

theorem residual_lower (O : OrrBlock K n s) (hs : n+1 ∣ s) (x : ArchBlock K n)
    (hx : x ∈ residualBox O) (v : InfinitePlace K) :
    x v ∈ lowerGroup _ _ ∧ GeneralLinearGroup.det (x v) = 1 := by
  obtain ⟨w,hw,_,⟨y,_,rfl⟩,rfl⟩ := hx
  exact ⟨(lowerGroup _ _).mul_mem (O.lower w hw v) (lower_diagonal _ _),
    by
      change GeneralLinearGroup.det (w v * continuousTorus v s y) = 1
      rw [map_mul,O.special _ hw,continuous_torus_det _ _ hs,mul_one]⟩

theorem residual_cover (O : OrrBlock K n s) (x : ArchBlock K n)
    (hx : ∀ v, GeneralLinearGroup.det (x v) = 1) :
    ∃ (γ : GL (Fin (n+1)) K), Arrow 1 1 γ ∧ GeneralLinearGroup.det γ = 1 ∧
      ∃ d ∈ O.D, ∃ w ∈ residualBox O, ∃ u : Fin n → ℕ,
        ∃ c : ArchBlock K n, (∀ v, c v ∈ O.C v) ∧ (∀ v, GeneralLinearGroup.det (c v) = 1) ∧
        x = blockMap K n γ * (blockMap K n d * (w * (fun v => torus v s u) * c)) := by
  obtain ⟨γ,hγ,hdet,d,hd,w,hw,y,hy,c,hc,hc',e⟩ := O.reduction x hx
  obtain ⟨u,z,he,hz⟩ := real_trace_floor O.a y hy
  refine ⟨γ,hγ,hdet,d,hd,w * (fun v => continuousTorus v s z),
    ⟨w,hw,_,⟨z,fun i _ => hz i,rfl⟩,rfl⟩,u,c,hc,hc',?_⟩
  rw [e,he]
  funext v
  simp only [Pi.mul_apply,continuous_torus_mul,continuous_torus_cast,mul_assoc]

end SelmerRank.HigherSiegel
