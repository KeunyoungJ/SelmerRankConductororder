import SelmerRank.CubicArchDiscrete

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {K : Type} [Field K]

def rootUnit (v : InfinitePlace K) (r : ℝ) : v.Completionˣ :=
  quarticNonzeroUnit (quarticArchReal v r)

def splitArch (r s : ℝ) : CubicArchGroup K := fun v =>
  splitPGL (rootUnit v r) (rootUnit v s)

theorem splitArch_mem (r s : ℝ) : splitArch r s ∈ parabolic K :=
  fun _ => ⟨_,_,_,_,_,upper_split _ _⟩

theorem rootUnit_mul (v : InfinitePlace K) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    rootUnit v (r*s) = rootUnit v r * rootUnit v s := by
  unfold rootUnit
  rw [map_mul,quarticNonzeroUnit_mul
    ((map_ne_zero_iff _ (quarticArchReal v).injective).mpr hr.ne')
    ((map_ne_zero_iff _ (quarticArchReal v).injective).mpr hs.ne')]

theorem splitArch_mul (r s u w : ℝ) (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hw : 0 < w) :
    splitArch (K:=K) (r*u) (s*w) = splitArch r s * splitArch u w := by
  funext v
  simp only [Pi.mul_apply,splitArch,rootUnit_mul v r u hr hu,rootUnit_mul v s w hs hw,
    upper_split,upper_mul,mul_zero,zero_mul,zero_add]
  congr 1
  simp [_root_.mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]

theorem splitArch_continuousOn (t : ℝ) (ht : 0 < t) :
    ContinuousOn (fun p : ℝ × ℝ => splitArch (K:=K) p.1 p.2) (Icc t 4 ×ˢ Icc t 4) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := Icc t 4 ×ˢ Icc t 4
  apply continuous_pi
  intro v
  let a := fun p : S => rootUnit v p.val.1
  let b := fun p : S => rootUnit v p.val.2
  have ha : Continuous (fun p => (a p).val) := by
    refine ((quarticArchReal_isometry v).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).congr ?_
    intro p
    exact (quarticNonzeroUnit_val
      ((map_ne_zero_iff _ (quarticArchReal v).injective).mpr (ht.trans_le p.property.1.1).ne')).symm
  have hb : Continuous (fun p => (b p).val) := by
    refine ((quarticArchReal_isometry v).continuous.comp
      (continuous_snd.comp continuous_subtype_val)).congr ?_
    intro p
    exact (quarticNonzeroUnit_val
      ((map_ne_zero_iff _ (quarticArchReal v).injective).mpr (ht.trans_le p.property.2.1).ne')).symm
  have h₁ : Continuous (fun p => ((a p*b p)⁻¹:v.Completionˣ).val) := by
    simp only [Units.val_inv_eq_inv_val,Units.val_mul]
    exact (ha.mul hb).inv₀ (fun p => (a p*b p).ne_zero)
  have h₂ : Continuous (fun p => ((b p)⁻¹:v.Completionˣ).val) := by
    simp only [Units.val_inv_eq_inv_val]
    exact hb.inv₀ (fun p => (b p).ne_zero)
  change Continuous (fun p : S => splitPGL (a p) (b p))
  simp only [upper_split]
  exact upper_continuous _ _ _ _ _ h₁ h₂ continuous_const continuous_const continuous_const

theorem root_split (r t : ℝ) (hr : t ≤ r) :
    ∃ i : ℕ, ∃ x ∈ Icc (min t 1) (4:ℝ), r = x*4^i := by
  by_cases h : 1 ≤ r
  · obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<4)
    have hp : 0 < (4:ℝ)^i := by positivity
    refine ⟨i,r/4^i,⟨(min_le_right _ _).trans ((one_le_div hp).mpr hi),?_⟩,
      (div_mul_cancel₀ _ hp.ne').symm⟩
    rw [div_le_iff₀ hp]
    rw [pow_succ,mul_comm] at hi'
    exact hi'.le
  · exact ⟨0,r,⟨(min_le_left _ _).trans hr,by linarith⟩,by simp⟩

theorem rankTwo_dyadic_cover (Ω : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (t : ℝ) (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (ht : 0 < t) :
    ∃ Ω' : Set (CubicArchGroup K), IsCompact Ω' ∧ Ω' ⊆ (parabolic K : Set (CubicArchGroup K)) ∧
      ∀ u ∈ Ω, ∀ r s, t ≤ r → t ≤ s → ∀ k ∈ C,
        ∃ i j, u * splitArch r s * k ∈ siegelBand Ω' (torus i j) C := by
  let L := Icc (min t 1) (4:ℝ)
  let A := (fun p : ℝ × ℝ => splitArch (K:=K) p.1 p.2) '' (L ×ˢ L)
  have hl : 0 < min t 1 := lt_min ht zero_lt_one
  have ha : IsCompact A := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (splitArch_continuousOn _ hl)
  refine ⟨Ω*A,hc.mul ha,?_,?_⟩
  · rintro _ ⟨u,hu,_,⟨⟨x,y⟩,_,rfl⟩,rfl⟩
    exact (parabolic K).mul_mem (hΩ hu) (splitArch_mem x y)
  · intro u hu r s hr hs k hk
    obtain ⟨i,x,hx,rfl⟩ := root_split r t hr
    obtain ⟨j,y,hy,rfl⟩ := root_split s t hs
    refine ⟨i,j,mem_siegelBand.mpr ⟨u*splitArch x y,⟨u,hu,_,⟨(x,y),⟨hx,hy⟩,rfl⟩,rfl⟩,k,hk,?_⟩⟩
    rw [splitArch_mul _ _ _ _ (hl.trans_le hx.1) (hl.trans_le hy.1) (by positivity) (by positivity),
      mul_assoc u (splitArch x y)]
    rfl

end SelmerRank.CubicSiegel

