import SelmerRank.QuarticShellRecordDiscrepancy

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open WeierstrassCurve Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {P D : Type}

theorem quarticShellWindow_measurable [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {Ω : (P × ArchPair K) × D → Prop} (hΩ : RealExpRegion _ Ω) (σ b : ArchSectionLabels K)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K) (t : P) :
    MeasurableSet (quarticShellWindow Ω σ b a Z hZ g t) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (ArchQuarticMixed K) := Pi.borelSpace
  rw [quarticShellWindow_eq]
  have h := (quarticShellWindowGraph_definable hΩ σ b).sigmaCompact_projection
  exact RealExpRegion.sigmaMeasurable (RealExpRegion.sigmaPreimage
    (f:=fun y : ArchQuarticMixed K => (quarticShellParams a Z g t,y)) (by fun_prop) h)

theorem quarticShellWindow_bounded (Ω : (P × ArchPair K) × D → Prop)
    (σ b : ArchSectionLabels K) (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (t : P) :
    Bornology.IsBounded (quarticShellWindow Ω σ b a Z hZ g t) := by
  obtain ⟨B,_,hb⟩ := quarticArchGrowth_compact {g} isCompact_singleton
  obtain ⟨R,hr,h⟩ := quarticShellWindow_box (P:=P) (D:=D) a B
  apply (Metric.isBounded_closedBall (x:=(0:ArchQuarticMixed K))
    (r:=R*Z^(quarticBoxExponent K 0))).subset
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
    (mul_nonneg (zero_le_one.trans hr) (Real.rpow_nonneg hZ.le _))]
  exact h Ω σ b Z hZ g 0 (hb g rfl Z) t y hy

theorem quarticShellWindow_residue_finite (q : QuarticAdelicClass K)
    (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n 5)
    (Ω : (P × ArchPair K) × D → Prop) (σ b : ArchSectionLabels K)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K) (t : P) :
    (quarticResidueArchPointSet q S n r (quarticShellWindow Ω σ b a Z hZ g t)).Finite := by
  let U := quarticShellWindow Ω σ b a Z hZ g t
  have h : (U ∩ (quarticCoefficientLattice q : Set (ArchQuarticMixed K))).Finite := by
    rw [←quarticCoefficientBasis_span]
    exact ZSpan.setFinite_inter (quarticCoefficientBasis q)
      (quarticShellWindow_bounded Ω σ b a Z hZ g t)
  apply (h.preimage quarticMixedCoeffs_injective.injOn).subset
  rintro f ⟨hf,_,hu⟩
  exact ⟨hu,(quarticCoefficientLattice_mem q _).mpr ⟨f,hf,rfl⟩⟩

local instance quarticBWCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

theorem archCompletionOfMixed_ext {x y : mixedSpace K}
    (h : ∀ v, archCompletionOfMixed v x = archCompletionOfMixed v y) : x = y := by
  have he (v : InfinitePlace K) : archMixedLinear v (x-y) = 0 := by
    rw [map_sub,←archCompletionOfMixed_apply,←archCompletionOfMixed_apply,h v,sub_self]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [←archMixedLinear_norm,he,norm_zero]

theorem archActualWindow_weight {σ b : ArchSectionLabels K} {p : ArchPair K}
    {hp : archRegular p} {s : ℝ} {hs : 0 < s} {g : QuarticArchGroup K} {f : QuarticArchSpace K}
    (h : archActualWindow σ b p hp s hs g f) :
    letI : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
    ∃ c : ArchSectionIndex (archSignVector (archPairCurve p)),
      archSignVector (archPairCurve p) = σ ∧ (fun v => (c v).val) = b ∧
      (quarticArchWindowWeight (uniformArchTuple (archPairCurve p) s hs c) f g
        (quarticArchSmallWindow K)).toReal = (archSignStabilizer σ : ℝ)⁻¹ := by
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
  obtain ⟨c,rfl,rfl,hh⟩ := h
  refine ⟨c,rfl,rfl,?_⟩
  rw [quarticArchSmallWindow_weight _ _ (uniformArchTuple_nonsingular (archPairCurve p) s hs c),
    uniformArchTuple_stabilizer,Set.indicator_of_mem hh,mul_one,ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

theorem archActualWindow_invariants {σ b : ArchSectionLabels K} {p : ArchPair K}
    {hp : archRegular p} {s : ℝ} {hs : 0 < s} {g : QuarticArchGroup K} {f : QuarticArchSpace K}
    (h : archActualWindow σ b p hp s hs g f) (v : InfinitePlace K) :
    (f v).normalizedA = archCompletionOfMixed v p.1 ∧
      (f v).normalizedB = archCompletionOfMixed v p.2 := by
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
  obtain ⟨c,_,_,u,_,he⟩ := h
  let r := uniformArchTuple (archPairCurve p) s hs c
  have hf : f = (g*u) • r := by rw [mul_smul,show u • r = g⁻¹ • f from he,smul_inv_smul]
  let M := quarticProjectiveRepresentative ((g*u) v).unop
  have hn := (r v).normalized_transform M.val M.det_ne_zero
  have hr := (uniformArchFiber v (archPairCurve p v) s hs (c v)).val.property
  rw [hf]
  exact ⟨hn.1.trans hr.1,hn.2.1.trans hr.2.1⟩

/-- Distinct labels cannot count the same point. In particular the existential
projection over invariant pairs adds no extra multiplicity. -/
theorem archActualWindow_unique {σ b σ' b' : ArchSectionLabels K} {p p' : ArchPair K}
    {hp : archRegular p} {hp' : archRegular p'} {s : ℝ} {hs : 0 < s}
    {g : QuarticArchGroup K} {f : QuarticArchSpace K}
    (h : archActualWindow σ b p hp s hs g f)
    (h' : archActualWindow σ' b' p' hp' s hs g f) :
    p = p' ∧ σ = σ' ∧ b = b' := by
  have h1 := archActualWindow_invariants h
  have h2 := archActualWindow_invariants h'
  have he : p = p' := Prod.ext
    (archCompletionOfMixed_ext (fun v => (h1 v).1.symm.trans (h2 v).1))
    (archCompletionOfMixed_ext (fun v => (h1 v).2.symm.trans (h2 v).2))
  subst p'
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
  obtain ⟨c,rfl,rfl,u,_,hu⟩ := h
  obtain ⟨d,rfl,rfl,u',_,hu'⟩ := h'
  have hd : (u'⁻¹*u) • uniformArchTuple (archPairCurve p) s hs c =
      uniformArchTuple (archPairCurve p) s hs d := by
    change u • uniformArchTuple (archPairCurve p) s hs c = g⁻¹ • f at hu
    change u' • uniformArchTuple (archPairCurve p) s hs d = g⁻¹ • f at hu'
    rw [mul_smul,hu,←hu',inv_smul_smul]
  have hcd : c = d := by
    funext v
    apply (uniformArchFiber_bijective v (archPairCurve p v) s hs).1
    exact Quotient.sound ⟨quarticProjectiveRepresentative ((u'⁻¹*u) v).unop,congrFun hd v⟩
  subst d
  exact ⟨rfl,rfl,rfl⟩

theorem quarticShellWindow_disjoint (Ω : (P × ArchPair K) × D → Prop)
    {σ b σ' b' : ArchSectionLabels K} (hn : (σ,b) ≠ (σ',b')) (a : IntegralContent K)
    (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K) (t : P) :
    Disjoint (quarticShellWindow Ω σ b a Z hZ g t)
      (quarticShellWindow Ω σ' b' a Z hZ g t) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,_,_,h⟩ ⟨_,_,_,h'⟩
  obtain ⟨_,hσ,hb⟩ := archActualWindow_unique h h'
  exact hn (Prod.ext hσ hb)

end SelmerRank.QuarticPoint
