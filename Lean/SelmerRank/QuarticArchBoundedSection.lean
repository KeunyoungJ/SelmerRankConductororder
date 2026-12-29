import SelmerRank.QuarticScaledBounds
import SelmerRank.QuarticArchProductMass

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open WeierstrassCurve Matrix NumberField
open scoped Classical MatrixGroups BigOperators ENNReal NumberField

namespace SelmerRank.QuarticPoint

section Transfer
variable {F M : Type} [NormedField F] [NormedField M] [CharZero F] [CharZero M]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

def HasBoundedSections (D : ℝ) : Prop :=
  ∀ q : SolubleOrbit W, ∃ f : SolubleFiber W,
    Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) f = q ∧
      ∀ i, ‖f.val.val.coeffs i‖ ≤ D

omit [W.IsShortNF] [W.IsElliptic] in
theorem pointModel_baseChange_map [Algebra F M] (P : W.toAffine.Point) :
    (pointModel W P).map (algebraMap F M) =
      pointModel (W⁄M) (Affine.Point.baseChange (W' := W) F M P) := by
  cases P with
  | zero => exact trivialQuartic_map _ _ _
  | some x y h =>
    let j := algebraMap F M
    change (pointQuartic W.a₄ x y).map j = pointQuartic (j W.a₄) (j x) (j y)
    simp [pointQuartic,BinaryQuartic.map,map_mul,map_pow,map_neg,map_sub,map_ofNat]

theorem boundedSections_of_isometry (e : F ≃+* M) (he : Isometry e)
    (D : ℝ) (h : letI : Algebra F M := e.toRingHom.toAlgebra
                 HasBoundedSections (W⁄M) D) : HasBoundedSections W D := by
  let : Algebra F M := e.toRingHom.toAlgebra
  intro q
  obtain ⟨P,rfl⟩ := pointOrbit_surjective W q
  let P' := Affine.Point.baseChange (W' := W) F M P
  obtain ⟨f,hf,hb⟩ := h (pointOrbit (W⁄M) P')
  obtain ⟨g,hg⟩ := Quotient.exact hf.symm
  let g₀ := GeneralLinearGroup.map e.symm.toRingHom g
  refine ⟨movedPoint W P g₀, movedPoint_orbit W P g₀,?_⟩
  have hh : ((pointModel W P).transform g₀.val).map e.toRingHom = f.val.val := by
    rw [BinaryQuartic.map_transform]
    have hm : g₀.val.map e.toRingHom = g.val := by
      ext i j
      change e (e.symm (g.val i j)) = g.val i j
      exact e.apply_symm_apply _
    have hp : (pointModel W P).map e.toRingHom = pointModel (W⁄M) P' :=
      pointModel_baseChange_map W P
    rw [hm,hp]
    exact hg
  intro i
  have hoc (a : BinaryQuartic F) : e (a.coeffs i) = (a.map e.toRingHom).coeffs i := by
    fin_cases i <;> rfl
  have hn (x : F) : ‖e x‖ = ‖x‖ := by simpa [dist_zero_right] using he.dist_eq x 0
  change ‖((pointModel W P).transform g₀.val).coeffs i‖ ≤ D
  rw [←hn,hoc,hh]
  exact hb i

end Transfer

theorem boundedSections_real (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]
    (s C : ℝ) (hs : 0 < s) (hA : ‖W.a₄‖ ≤ C*s^2) (hB : ‖W.a₆‖ ≤ C*s^3) :
    HasBoundedSections W (s*(6*(1+2*C))) := by
  have ha : ‖W.a₄/s^2‖ ≤ C := by
    rw [norm_div,norm_pow,Real.norm_of_nonneg hs.le,div_le_iff₀ (pow_pos hs _)]
    exact hA
  have hb : ‖W.a₆/s^3‖ ≤ C := by
    rw [norm_div,norm_pow,Real.norm_of_nonneg hs.le,div_le_iff₀ (pow_pos hs _)]
    exact hB
  have ht (q : SolubleOrbit W) : ∃ f : SolubleFiber W,
      Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) f = q ∧
        ∀ i, ‖f.val.val.coeffs i‖ ≤ ‖s‖*(6*(1+2*C)) := by
    have hn := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨scaledIdentity W s hs.ne',(scaledIdentity_real_neg W h s hs.ne' q).symm,
        scaledIdentity_bound W s hs.ne' C ha hb⟩
    obtain ⟨t⟩ := realRoot_triple W h
    rcases t.orbit_cases q with hq|hq
    · exact ⟨scaledIdentity W s hs.ne',(scaledIdentity_orbit W s hs.ne').trans hq.symm,
        scaledIdentity_bound W s hs.ne' C ha hb⟩
    · exact ⟨t.scaledLow s hs,(t.scaledLow_orbit s hs).trans hq.symm,
        t.scaledLow_bound s hs C ha hb⟩
  rw [Real.norm_of_nonneg hs.le] at ht
  exact ht

theorem boundedSections_complex (W : WeierstrassCurve ℂ) [W.IsShortNF] [W.IsElliptic]
    (s C : ℝ) (hs : 0 < s) (hA : ‖W.a₄‖ ≤ C*s^2) (hB : ‖W.a₆‖ ≤ C*s^3) :
    HasBoundedSections W (s*(6*(1+2*C))) := by
  have he : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_of_nonneg hs.le]
  have ha : ‖W.a₄/(s:ℂ)^2‖ ≤ C := by
    rw [norm_div,norm_pow,he,div_le_iff₀ (pow_pos hs _)]
    exact hA
  have hb : ‖W.a₆/(s:ℂ)^3‖ ≤ C := by
    rw [norm_div,norm_pow,he,div_le_iff₀ (pow_pos hs _)]
    exact hB
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  intro q
  refine ⟨scaledIdentity W _ hn,(scaledIdentity_complex W _ hn q).symm,?_⟩
  simpa only [he] using scaledIdentity_bound W _ hn C ha hb

variable {K : Type} [Field K] [NumberField K] (v : InfinitePlace K)
local instance archSectionCharZero : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

theorem boundedSections_infinitePlace (W : WeierstrassCurve v.Completion)
    [W.IsShortNF] [W.IsElliptic] (s C : ℝ) (hs : 0 < s)
    (hA : ‖W.a₄‖ ≤ C*s^2) (hB : ‖W.a₆‖ ≤ C*s^3) :
    HasBoundedSections W (s*(6*(1+2*C))) := by
  rcases v.isReal_or_isComplex with hr|hc
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
    have he : Isometry e := (InfinitePlace.Completion.isometryEquivRealOfIsReal hr).isometry_toFun
    let : Algebra v.Completion ℝ := e.toRingHom.toAlgebra
    have hn (x : v.Completion) : ‖e x‖ = ‖x‖ := by simpa [dist_zero_right] using he.dist_eq x 0
    exact boundedSections_of_isometry W e he _ (boundedSections_real (W⁄ℝ) s C hs
      ((hn W.a₄).trans_le hA) ((hn W.a₆).trans_le hB))
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    have he : Isometry e := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).isometry_toFun
    let : Algebra v.Completion ℂ := e.toRingHom.toAlgebra
    have hn (x : v.Completion) : ‖e x‖ = ‖x‖ := by simpa [dist_zero_right] using he.dist_eq x 0
    exact boundedSections_of_isometry W e he _ (boundedSections_complex (W⁄ℂ) s C hs
      ((hn W.a₄).trans_le hA) ((hn W.a₆).trans_le hB))

section Tuple
variable (W : ∀ w : InfinitePlace K, WeierstrassCurve w.Completion)
  [∀ w, (W w).IsShortNF] [∀ w, (W w).IsElliptic]

def ArchSectionComplete
    (r : ∀ w : InfinitePlace K, SolubleOrbit (W w) → SolubleFiber (W w)) : Prop :=
  ∀ f : ∀ w, SolubleFiber (W w), ∃! o : ArchOrbit W, ∃ g : QuarticArchGroup K,
    g • archTuple W r o = (fun w => (f w).val.val : QuarticArchSpace K)

omit [∀ w, (W w).IsShortNF] [∀ w, (W w).IsElliptic] in
theorem archSectionComplete_of_section
    (r : ∀ w : InfinitePlace K, SolubleOrbit (W w) → SolubleFiber (W w))
    (hr : ∀ w q, Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (r w q) = q) :
    ArchSectionComplete W r := by
  intro f
  let o : ArchOrbit W := fun w => Quotient.mk _ (f w)
  have he (w : InfinitePlace K) : ∃ g : GL (Fin 2) w.Completion,
      (r w (o w)).val.val.transform g.val = (f w).val.val := Quotient.exact (hr w (o w))
  choose g hg using he
  refine ⟨o,⟨(fun w => MulOpposite.op (ProjGenLinGroup.mk (g w))),?_⟩,?_⟩
  · funext w
    exact (quarticProjective_smul_mk _ (g w)).trans (hg w)
  · rintro p ⟨h,hh⟩
    funext w
    have hp : Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (r w (p w)) =
        o w := Quotient.sound ⟨quarticProjectiveRepresentative (h w).unop,congrFun hh w⟩
    exact (hr w (p w)).symm.trans hp

/-- One uniformly bounded representative in each soluble archimedean
orbit, with the reciprocal stabilizer sum in the actual product group. -/
theorem exists_bounded_arch_section (s C : ℝ) (hs : 0 < s)
    (hA : ∀ w, ‖(W w).a₄‖ ≤ C*s^2) (hB : ∀ w, ‖(W w).a₆‖ ≤ C*s^3) :
    ∃ r : ∀ w : InfinitePlace K, SolubleOrbit (W w) → SolubleFiber (W w),
      (∀ w q, Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (r w q) = q) ∧
      ArchSectionComplete W r ∧
      (∀ w q i, ‖(r w q).val.val.coeffs i‖ ≤ s*(6*(1+2*C))) ∧
      (∑' o : ArchOrbit W,
        (Nat.card (MulAction.stabilizer (QuarticArchGroup K) (archTuple W r o)):ℝ≥0∞)⁻¹) =
          ENNReal.ofReal (1/2^(Module.finrank ℚ K)) := by
  have he (w : InfinitePlace K) := boundedSections_infinitePlace w (W w) s C hs (hA w) (hB w)
  unfold HasBoundedSections at he
  choose r hr hb using he
  exact ⟨r,hr,archSectionComplete_of_section W r hr,hb,solubleOrbit_mass_arch_ennreal W r⟩

end Tuple
end SelmerRank.QuarticPoint
