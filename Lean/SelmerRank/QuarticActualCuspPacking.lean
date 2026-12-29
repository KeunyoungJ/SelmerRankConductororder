import SelmerRank.CuspCoordinatePacking
import SelmerRank.QuarticFirstOrder
import SelmerRank.QuarticProjectiveRoots

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticCuspLogSize (t s : ℝ) (i : Fin 5) := t + ((i.val:ℝ) - 2) * s

theorem quarticCuspLogSize_sum (t s : ℝ) : (∑ i, quarticCuspLogSize t s i) = 5*t := by
  simp [quarticCuspLogSize,Fin.sum_univ_succ]
  ring

theorem quarticCuspLogSize_min (t s : ℝ) (hs : 0 ≤ s) (i : Fin 5) :
    quarticCuspLogSize t s 0 ≤ quarticCuspLogSize t s i := by
  unfold quarticCuspLogSize
  simp only [Fin.val_zero,Nat.cast_zero]
  gcongr
  exact Nat.cast_nonneg _

theorem quarticCuspLogPacking
    (S : Finset (BinaryQuartic K)) (g : GL (Fin 2) K)
    (I : Fin 5 → IntegralContent K) (a : Fin 5 → Kˣ)
    (t s c : ℝ) (hs : 0 ≤ s) (hc : c ≤ 0)
    (hroot : ∀ f ∈ S, ¬ f.projectiveRoots.Nonempty)
    (hbox : ∀ f ∈ S, ∀ i, let y := (a i:K) * (f.transform g.val).coeffs i
      y ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K y‖ ≤ Real.exp ((quarticCuspLogSize t s i-c)/(Module.finrank ℚ K:ℝ))) :
    (S.card:ℝ) ≤ (cuspCoordinateConstant K c)^5 * Real.exp (5*t) := by
  by_cases hS : S.Nonempty
  · obtain ⟨f,hf⟩ := hS
    have hn : (f.transform g.val).coeffs 0 ≠ 0 := by
      intro h
      apply hroot f hf
      exact ⟨_,(f.mem_projectiveRoots_transform g _).mp
        ((f.transform g.val).mem_projectiveRoots_infinity.mpr h)⟩
    have h0 := (integralCoordinate_norm_ge_one (I 0) _ (hbox f hf 0).1
      (mul_ne_zero (a 0).ne_zero hn)).trans (hbox f hf 0).2
    have hpos : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
    have hmin := sub_nonneg.mp ((le_div_iff₀ hpos).mp (Real.one_le_exp_iff.mp h0) |>.trans' (by simp))
    have hall (i : Fin 5) : c ≤ quarticCuspLogSize t s i :=
      hmin.trans (quarticCuspLogSize_min t s hs i)
    let e := fun f : BinaryQuartic K => (f.transform g.val).coeffs
    have hinj : Function.Injective e := by
      intro x y h
      have ht := congrArg BinaryQuartic.ofCoeffs h
      simp only [e,BinaryQuartic.ofCoeffs_coeffs] at ht
      have hh := congrArg (fun z : BinaryQuartic K => z.transform g.val⁻¹) ht
      simpa only [BinaryQuartic.transform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr g.det_ne_zero),
        BinaryQuartic.transform_one] using hh
    have he : Finset.univ.filter (fun i => c ≤ quarticCuspLogSize t s i) = Finset.univ := by
      ext i
      simp [hall]
    have hb := cuspCoordinatePacking_bound (S.image e) I a (quarticCuspLogSize t s) c hc
      (by intro y hy; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hy; exact hbox f hf)
    rwa [Finset.card_image_of_injective _ hinj,Fintype.card_fin,he,quarticCuspLogSize_sum] at hb
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (cuspCoordinateConstant_one_le c hc)) _)
      (Real.exp_pos _).le

theorem quarticCuspPacking
    (S : Finset (BinaryQuartic K)) (g : GL (Fin 2) K)
    (I : Fin 5 → IntegralContent K) (a : Fin 5 → Kˣ)
    (Z r B : ℝ) (hZ : 0 < Z) (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hroot : ∀ f ∈ S, ¬ f.projectiveRoots.Nonempty)
    (hbox : ∀ f ∈ S, ∀ i, let y := (a i:K) * (f.transform g.val).coeffs i
      y ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K y‖ ≤ B*Z^(1/(6*(Module.finrank ℚ K:ℝ)))*(r^i.val/r^2)) :
    (S.card:ℝ) ≤ (cuspCoordinateConstant K (-(Module.finrank ℚ K:ℝ) * Real.log B))^5 *
      Z^(5/6:ℝ) := by
  let n := (Module.finrank ℚ K:ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hr' := zero_lt_one.trans_le hr
  have hB' := zero_lt_one.trans_le hB
  let s := n * Real.log r
  let t := Real.log Z / 6
  let c := -n * Real.log B
  have hs : 0 ≤ s := mul_nonneg hn.le (Real.log_nonneg hr)
  have hc : c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) (Real.log_nonneg hB)
  have he (i : Fin 5) : Real.exp ((quarticCuspLogSize t s i-c)/n) =
      B*Z^(1/(6*n))*(r^i.val/r^2) := by
    rw [show (quarticCuspLogSize t s i-c)/n =
      Real.log B + Real.log Z*(1/(6*n)) + ((i.val:ℝ)*Real.log r - (2:ℕ)*Real.log r) by
        unfold quarticCuspLogSize t s c
        push_cast
        field_simp
        ring]
    rw [Real.exp_add,Real.exp_add,Real.exp_log hB',Real.exp_sub,Real.exp_nat_mul,
      Real.exp_nat_mul,Real.exp_log hr',Real.rpow_def_of_pos hZ]
  have hz : Real.exp (5*t) = Z^(5/6:ℝ) := by
    rw [Real.rpow_def_of_pos hZ]
    unfold t
    ring_nf
  rw [←hz]
  apply quarticCuspLogPacking S g I a t s c hs hc hroot
  intro f hf i
  refine ⟨(hbox f hf i).1,(hbox f hf i).2.trans_eq (he i).symm⟩

end SelmerRank
