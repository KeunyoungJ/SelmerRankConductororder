import SelmerRank.HigherOrrInput

/-! Determinant normalization at one archimedean place. A central
factor fixes the determinant norms and two compact phases give
a determinant-one representative in each block. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] {m n k : ℕ} (v : InfinitePlace K)

theorem determinant_phase (g : GL (Fin (n+1)) v.Completion) :
    let p := phaseBlock n (GeneralLinearGroup.det g)
    GeneralLinearGroup.det (g * p⁻¹) = 1 := by
  dsimp only
  rw [map_mul,map_inv,phase_block_det,mul_inv_cancel]

theorem norm_rescale (d : v.Completionˣ) (n : ℕ) (hn : 0 < n) :
    ∃ t : v.Completionˣ, ‖(d * t^n).val‖ = 1 := by
  have hd : 0 < ‖d.val‖ := norm_pos_iff.mpr d.ne_zero
  let x := ‖d.val‖ ^ (-(n:ℝ)⁻¹)
  have hx : 0 < x := by unfold x; positivity
  have h : quarticArchReal v x ≠ 0 := (map_ne_zero_iff _ (quarticArchReal v).injective).mpr hx.ne'
  refine ⟨Units.mk0 _ h,?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val,norm_mul,norm_pow]
  change ‖d.val‖ * ‖quarticArchReal v x‖ ^ n = 1
  rw [quarticArchReal_norm,abs_of_pos hx]
  dsimp only [x]
  rw [←Real.rpow_mul_natCast hd.le,neg_mul,inv_mul_cancel₀ (by positivity),Real.rpow_neg hd.le,
    Real.rpow_one,mul_inv_cancel₀ hd.ne']

theorem norm_second (g : Ker v.Completion m n k) (h : ‖g.val.2.val.det‖ = 1) (hk : 0 < k) :
    ‖g.val.1.val.det‖ = 1 := by
  have e := congrArg (fun t : v.Completionˣ => ‖t.val‖) g.property
  change ‖g.val.1.val.det^k * g.val.2.val.det‖ = ‖(1:v.Completion)‖ at e
  rw [norm_mul,norm_pow,h,mul_one,norm_one] at e
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp (e.trans (one_pow k).symm)

theorem norm_first (g : Ker v.Completion m n k) (h : ‖g.val.1.val.det‖ = 1) :
    ‖g.val.2.val.det‖ = 1 := by
  have e := congrArg (fun t : v.Completionˣ => ‖t.val‖) g.property
  change ‖g.val.1.val.det^k * g.val.2.val.det‖ = ‖(1:v.Completion)‖ at e
  rw [norm_mul,norm_pow,h,one_pow,one_mul,norm_one] at e
  exact e

theorem norm_four_pair (g : QuadricWeilGroup.Kernel v.Completion) :
    ∃ t : v.Completionˣ, let y := g * QuadricWeilGroup.central t
      ‖y.val.1.val.det‖ = 1 ∧ ‖y.val.2.val.det‖ = 1 := by
  obtain ⟨t,ht⟩ := norm_rescale v (QuadricWeilGroup.detSecond g.val) 4 (by decide)
  let y := g * QuadricWeilGroup.central t
  have e : ‖y.val.2.val.det‖ = 1 := by
    change ‖(QuadricWeilGroup.detSecond (g.val * (QuadricWeilGroup.central t).val)).val‖ = 1
    rw [map_mul,QuadricWeilGroup.central_detSecond]
    exact ht
  exact ⟨t,norm_second (m:=2) (n:=4) (k:=1) v y e (by decide),e⟩

theorem norm_five_pair (g : PfaffianWeilGroup.Kernel v.Completion) :
    ∃ t : v.Completionˣ, let y := g * PfaffianWeilGroup.central t
      ‖y.val.1.val.det‖ = 1 ∧ ‖y.val.2.val.det‖ = 1 := by
  obtain ⟨t,ht⟩ := norm_rescale v (PfaffianWeilGroup.detFirst g.val) 5 (by decide)
  let y := g * PfaffianWeilGroup.central t
  have e : ‖y.val.1.val.det‖ = 1 := by
    change ‖(PfaffianWeilGroup.detFirst (g.val * (PfaffianWeilGroup.central t).val)).val‖ = 1
    rw [map_mul,PfaffianWeilGroup.central_detFirst]
    exact ht
  exact ⟨t,e,norm_first (m:=5) (n:=5) (k:=2) v y e⟩

end SelmerRank.HigherSiegel
