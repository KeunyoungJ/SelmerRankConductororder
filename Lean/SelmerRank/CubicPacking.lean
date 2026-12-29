import SelmerRank.CuspLatticeTail
import SelmerRank.CubicInvariantTransform
import SelmerRank.TernaryCubicExactOrderCusp

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open WeierstrassCurve Matrix NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField MatrixGroups ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Pointwise version of the root saving, usable for dyadic Siegel bands. -/
theorem cuspLattice_card_root_bound {D : CuspData} {r scale : ℕ}
    (hscale : 0 < scale) (hD : D.TorusCompatible r scale)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (s : Fin r → ℝ) (hs : ∀ k,1 ≤ s k) (t c : ℝ) (hc : c ≤ 0)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ) (S : Finset (CuspVector D K))
    (k : Fin r) (hS : ∀ x ∈ S, ∀ i, (a i:K)*x i ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K ((a i:K)*x i)‖≤
        Real.exp ((cuspCoordinateLogSize D r scale s t i.val-c)/(Module.finrank ℚ K:ℝ)))
    (hgood : ∀ x ∈ S, ∀ U : Finset ℕ, (∀ i : D.coords, i.val ∈ U → x i=0) →
      ∀ b ∈ D.forbidden, ¬ b ⊆ U) :
    (S.card:ℝ) ≤ (cuspCoordinateConstant K c)^D.coords.card *
      Real.exp ((D.coords.card:ℝ)*t-(D.coords.card:ℝ)*c-Real.log (s k) +
        ∑ j ∈ Finset.range D.roots.length, logWeight r scale (cuspLogCoordinates s)
          (D.roots.getD j [])) := by
  have hC := pow_nonneg (zero_le_one.trans (cuspCoordinateConstant_one_le (K:=K) c hc)) D.coords.card
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    let U := forcedZeroSet D r scale (cuspLogCoordinates s) t c
    have hU := forcedZeroSet_downClosed hD _ (cuspLogCoordinates_nonneg s hs) t c
    obtain ⟨j,hj,hj',he⟩ := CuspData.logRoot_simple hD hscale (cuspLogCoordinates s)
      k.val (Finset.mem_range.mpr k.isLt)
    have hforb := hgood x hx U (fun i hi =>
      cuspCoordinate_forced_zero D r scale s t c I a x i (hS x hx i).1 (hS x hx i).2 hi)
    obtain ⟨f,hf⟩ := assign U hU hforb j hj
    have hbound := cuspLogProduct_bound hD _ (cuspLogCoordinates_nonneg s hs) U hU.1 j hj' f hf t c hc
      (fun _ hi => le_of_not_gt fun hz => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hz⟩))
    rw [he,show cuspLogCoordinates s k.val = Real.log (s k) by simp [cuspLogCoordinates,k.isLt]] at hbound
    have hpack := cuspCoordinatePacking_bound S I a
      (fun i => cuspCoordinateLogSize D r scale s t i.val) c hc hS
    rw [cuspLogSize_sum_nonzero,Fintype.card_coe] at hpack
    exact hpack.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hbound)) hC)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg hC (Real.exp_pos _).le

def TernaryCubic.CuspGood (f : TernaryCubic K) : Prop :=
  ∀ U : Finset ℕ, (∀ i∈U, ternaryCubicModelCoeff f.coordinates i=0) →
    ∀ b∈cuspData3.forbidden, ¬ b⊆U

theorem TernaryCubic.cuspGood_of_flex (f : TernaryCubic K) (hdisc : ternaryCubicDiscriminant f.coordinates≠0)
    (D : CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)
    (hD : ∀ p∈D.support,p∈projectiveImage (F:=AlgebraicClosure K)
      {t | cubicCurvePoint (fun i=>algebraMap K (AlgebraicClosure K) (f.coordinates i)) t ∧ t 2=0})
    (hdeg : D.sum (fun _ n=>n)=3)
    {C : Type} (classOf : (CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)→C)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 3) (hc : cocycleClass c≠0)
    (e : GeometricTorsion W 3 ≃ CubicFlexSet f.coordinates classOf D)
    (he : ∀ σ P,(e (cocycleAction c σ P)).val=cubicGaloisProjectiveMap σ (e P).val)

    : f.CuspGood :=
  cubic_exactOrder_downset_avoids f.coordinates hdisc D hD hdeg classOf W c hc e he

def cubicCuspIndex (i : cuspData3.coords) : Fin 10 :=
  ⟨i.val,Finset.mem_range.mp i.property⟩

def cubicCuspChart (g : GL (Fin 3) K) (f : TernaryCubic K) : CuspVector cuspData3 K :=
  fun i => (f.transform g.val).coordinates (cubicCuspIndex i)

omit [NumberField K] in
theorem cubicCuspChart_injective (g : GL (Fin 3) K) :
    Function.Injective (cubicCuspChart g) := by
  intro f h he
  have h₁ : (f.transform g.val).coordinates = (h.transform g.val).coordinates :=
    funext fun i => congrFun he ⟨i.val,Finset.mem_range.mpr i.isLt⟩
  have h₂ := congrArg TernaryCubic.ofCoordinates h₁
  rw [TernaryCubic.ofCoordinates_coordinates,TernaryCubic.ofCoordinates_coordinates] at h₂
  have h₃ := congrArg (fun z : TernaryCubic K => z.transform g.val⁻¹) h₂
  simpa only [TernaryCubic.transform_mul,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr g.det_ne_zero),TernaryCubic.transform_one] using h₃

theorem cubicCuspRootLog (s : Fin 2 → ℝ) :
    (∑ j ∈ Finset.range cuspData3.roots.length, logWeight 2 3 (cuspLogCoordinates s)
      (cuspData3.roots.getD j [])) = 2*Real.log (s 0) + 2*Real.log (s 1) := by
  norm_num [cuspData3,logWeight,Finset.sum_range_succ,cuspLogCoordinates,List.getD]
  ring

theorem cubicCuspLogPacking (S : Finset (TernaryCubic K)) (g : GL (Fin 3) K)
    (I : Fin 10 → IntegralContent K) (a : Fin 10 → Kˣ)
    (s : Fin 2 → ℝ) (hs : ∀ k,1 ≤ s k) (t c : ℝ) (hc : c ≤ 0)
    (hgood : ∀ f ∈ S, (f.transform g.val).CuspGood)
    (hbox : ∀ f ∈ S, ∀ i : Fin 10, let y := (a i:K)*(f.transform g.val).coordinates i
      y ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K y‖ ≤ Real.exp ((cuspCoordinateLogSize cuspData3 2 3 s t i.val-c)/
        (Module.finrank ℚ K:ℝ))) (k : Fin 2) :
    (S.card:ℝ) ≤ (cuspCoordinateConstant K c)^10 *
      Real.exp (10*t-10*c-Real.log (s k)+(2*Real.log (s 0)+2*Real.log (s 1))) := by
  have hh := cuspLattice_card_root_bound (by decide : 0<3) cuspTorus3 cuspAssignment3
    s hs t c hc (I ∘ cubicCuspIndex) (a ∘ cubicCuspIndex) (S.image (cubicCuspChart g)) k
    (by
      intro x hx i
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
      exact hbox f hf (cubicCuspIndex i))
    (by
      intro x hx U hz
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
      apply hgood f hf U
      intro i hi
      unfold ternaryCubicModelCoeff
      split
      · rename_i hil
        exact hz ⟨i,Finset.mem_range.mpr hil⟩ hi
      · rfl)
  rw [Finset.card_image_of_injective _ (cubicCuspChart_injective g),cubicCuspRootLog,
    show cuspData3.coords.card=10 by decide] at hh
  norm_num at hh
  exact hh

def cubicSplitWeight (r s : ℝ) (i : Fin 10) : ℝ :=
  r^(cubicCoefficientExponents i 1+cubicCoefficientExponents i 2) *
    s^(cubicCoefficientExponents i 2) / (r^2*s)

theorem cubicSplitWeight_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (i : Fin 10) :
    0 ≤ cubicSplitWeight r s i := by unfold cubicSplitWeight; positivity

theorem cubicSplitWeight_transform {F : Type} [NormedField F] (f : TernaryCubic F)
    (r s : F) (i : Fin 10) :
    ‖(f.transform (diagonal ![1,r,r*s])).coordinates i‖ =
      ‖f.coordinates i‖ * cubicSplitWeight ‖r‖ ‖s‖ i := by
  simp only [cubicDiagonal_transform,cubicDiagonalCoeffs,Fin.prod_univ_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,show ![1,r,r*s] 2=r*s by rfl,one_pow,one_mul,
    norm_mul,norm_inv,norm_pow,cubicSplitWeight,pow_add,mul_pow]
  ring

theorem cubicSplitWeight_log (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (n : ℕ) (i : Fin 10) :
    logWeight 2 3 (cuspLogCoordinates ![r^n,s^n])
      (cuspData3.weights.getD i.val []) = n * Real.log (cubicSplitWeight r s i) := by
  unfold cubicSplitWeight
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  fin_cases i <;> norm_num [cuspWeights3_check,cubicCoefficientExponents,logWeight,cuspLogCoordinates,
    Finset.sum_range_succ,List.getD,Real.log_pow] <;> ring_nf <;> simp

def cubicCuspConstant (K : Type) [Field K] [NumberField K] (B : ℝ) : ℝ :=
  let c := -(Module.finrank ℚ K:ℝ) * Real.log B
  (cuspCoordinateConstant K c)^10 * Real.exp (-10*c)

theorem cubicCuspConstant_nonneg (B : ℝ) : 0 ≤ cubicCuspConstant K B := by
  unfold cubicCuspConstant
  dsimp only
  exact mul_nonneg (Even.pow_nonneg (by decide : Even 10) _) (Real.exp_pos _).le

/-- At every split diagonal (1,r,r*s), the point count saves the larger
simple-root norm against the reciprocal Haar volume of the band. -/
theorem cubicCuspPacking (S : Finset (TernaryCubic K)) (g : GL (Fin 3) K)
    (I : Fin 10 → IntegralContent K) (a : Fin 10 → Kˣ)
    (Z r s B : ℝ) (hZ : 0 < Z) (hr : 1 ≤ r) (hs : 1 ≤ s) (hB : 1 ≤ B)
    (hgood : ∀ f ∈ S, (f.transform g.val).CuspGood)
    (hbox : ∀ f ∈ S, ∀ i : Fin 10, let y := (a i:K)*(f.transform g.val).coordinates i
      y ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K y‖ ≤ B*Z^(1/(12*(Module.finrank ℚ K:ℝ)))*cubicSplitWeight r s i) :
    let n := Module.finrank ℚ K
    (S.card:ℝ) * max (r^n) (s^n) ≤ cubicCuspConstant K B * Z^(5/6:ℝ) * (r*s)^(2*n) := by
  intro n
  have hn : (0:ℝ)<n := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hr' := zero_lt_one.trans_le hr
  have hs' := zero_lt_one.trans_le hs
  have hB' := zero_lt_one.trans_le hB
  let u : Fin 2 → ℝ := ![r^n,s^n]
  have hu (k : Fin 2) : 1 ≤ u k := by
    fin_cases k
    · exact one_le_pow₀ hr
    · exact one_le_pow₀ hs
  let t := Real.log Z / 12
  let c := -(n:ℝ) * Real.log B
  have hc : c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) (Real.log_nonneg hB)
  have he (i : Fin 10) :
      Real.exp ((cuspCoordinateLogSize cuspData3 2 3 u t i.val-c)/(n:ℝ)) =
        B * Z^(1/(12*(n:ℝ))) * cubicSplitWeight r s i := by
    have hw : 0 < cubicSplitWeight r s i := by unfold cubicSplitWeight; positivity
    rw [cuspCoordinateLogSize,cubicSplitWeight_log r s hr' hs' n i,
      show (t+(n:ℝ)*Real.log (cubicSplitWeight r s i)-c)/(n:ℝ) =
        Real.log B + Real.log Z*(1/(12*(n:ℝ))) + Real.log (cubicSplitWeight r s i) by
          unfold t c; field_simp; ring,Real.exp_add,Real.exp_add,
      Real.exp_log hB',Real.exp_log hw,Real.rpow_def_of_pos hZ]
  obtain ⟨k,hk⟩ : ∃ k : Fin 2, u k = max (r^n) (s^n) := by
    rcases le_total (r^n) (s^n) with h|h
    · exact ⟨1,(max_eq_right h).symm⟩
    · exact ⟨0,(max_eq_left h).symm⟩
  have hcnt := cubicCuspLogPacking S g I a u hu t c hc hgood
    (fun f hf i => ⟨(hbox f hf i).1,(hbox f hf i).2.trans_eq (he i).symm⟩) k
  rw [← hk]
  refine (mul_le_mul_of_nonneg_right hcnt (zero_le_one.trans (hu k))).trans_eq ?_
  have ht : Real.exp (10*t) = Z^(5/6:ℝ) := by
    rw [Real.rpow_def_of_pos hZ]; unfold t; ring_nf
  have hw : Real.exp (2*Real.log (u 0)+2*Real.log (u 1)) = (r*s)^(2*n) := by
    rw [Real.exp_add,show (2:ℝ)=(2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le (hu 0)), Real.exp_log (zero_lt_one.trans_le (hu 1)),
      Nat.mul_comm 2 n,pow_mul,mul_pow]
    change (r^n)^2 * (s^n)^2 = _
    ring
  change _ = (cuspCoordinateConstant K c)^10 * Real.exp (-10*c) * _ * _
  rw [Real.exp_add,hw,Real.exp_sub,Real.exp_log (zero_lt_one.trans_le (hu k)),
    show 10*t-10*c = 10*t+(-10*c) by ring,Real.exp_add,ht]
  have huk : u k ≠ 0 := (zero_lt_one.trans_le (hu k)).ne'
  field_simp

end SelmerRank


