import SelmerRank.QuarticTorsionBridge
import SelmerRank.ShortPointCoordinates

/-! The two-torsion comparison over a characteristic-zero field, including
the algebraic closures of completions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

def canonical : BinaryQuartic F := trivialQuartic W.a₄ W.a₆

theorem canonical_nonsingular [W.IsElliptic] : (canonical W).nonsingular := by
  have h := (isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W)))
  rw [Δ_of_isShortNF] at h
  have hd : 4*W.a₄^3+27*W.a₆^2 ≠ 0 := by
    intro he
    apply h
    rw [he,mul_zero]
  change 4*(trivialQuartic W.a₄ W.a₆).I^3-(trivialQuartic W.a₄ W.a₆).J^2 ≠ 0
  rw [(trivialQuartic_invariants _ _).1,(trivialQuartic_invariants _ _).2]
  have he : 4*(-48*W.a₄)^3-(-1728*W.a₆)^2 = -110592*(4*W.a₄^3+27*W.a₆^2) := by ring
  rw [he]
  exact mul_ne_zero (by norm_num) hd

abbrev Torsion := {P : W.toAffine.Point // 2 • P=0}
abbrev Stabilizer := MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (canonical W)

def branch : Torsion W → (canonical W).projectiveRoots
  | ⟨.zero,_⟩ => ⟨projectiveInfinity F,(BinaryQuartic.mem_projectiveRoots_infinity _).mpr rfl⟩
  | ⟨.some x y h,ht⟩ => ⟨projectiveAffine x,by
    have hy : y=0 := by
      rw [twoTorsion_y_eq W h ht,W.a₁_of_isShortNF,W.a₃_of_isShortNF]
      ring
    have he := shortPoint_equation W x y h
    rw [hy,zero_pow (by decide : 2 ≠ 0),shortRhs] at he
    rw [canonical,trivialQuartic_mem_affine,Multiset.mem_toFinset,
      Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _)]
    simpa [cubicRootsPoly_eval] using he.symm⟩

theorem branch_bijective [W.IsElliptic] : Function.Bijective (branch W) := by
  constructor
  · rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h =>
        exact (projectiveInfinity_ne_affine x (congrArg Subtype.val he)).elim
    | some x y h =>
      cases Q with
      | zero => exact (projectiveInfinity_ne_affine x (congrArg Subtype.val he).symm).elim
      | some u v h' =>
        have hx : x=u := projectiveAffine_injective (congrArg Subtype.val he)
        have hy : y=v := by
          rw [twoTorsion_y_eq W h hP,twoTorsion_y_eq W h' hQ,hx]
        exact Subtype.ext (Affine.Point.some.injEq .. |>.mpr ⟨hx,hy⟩)
  · intro q
    rcases projectivePoint_eq_infinity_or_affine q.val with h|⟨x,h⟩
    · exact ⟨⟨0,by simp⟩,Subtype.ext h.symm⟩
    · have hx := q.property
      rw [h,canonical,trivialQuartic_mem_affine,Multiset.mem_toFinset,
        Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _)] at hx
      change (cubicRootsPoly W.a₄ W.a₆).eval x = 0 at hx
      rw [cubicRootsPoly_eval] at hx
      have he : W.toAffine.Equation x 0 := by
        apply (Affine.equation_iff _ _).mpr
        simp [hx]
      let hn := Affine.equation_iff_nonsingular.mp he
      refine ⟨⟨Affine.Point.some x 0 hn,?_⟩,Subtype.ext h.symm⟩
      rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
      simp [Affine.negY]

variable [W.IsElliptic]

def equiv : Stabilizer W ≃ Torsion W :=
  (Equiv.ofBijective _ (trivialQuarticStabilizerRoot_bijective _ _ (canonical_nonsingular W))).trans
    (Equiv.ofBijective _ (branch_bijective W)).symm

theorem equiv_branch (s : Stabilizer W) :
    branch W (equiv W s) = trivialQuarticStabilizerRoot W.a₄ W.a₆ s :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ (branch_bijective W)) _

theorem equiv_one : (equiv W 1).val=0 := by
  have he : equiv W 1 = (⟨0,by simp⟩ : Torsion W) := by
    apply (branch_bijective W).1
    rw [equiv_branch]
    exact Subtype.ext (trivialQuarticStabilizerRoot_one _ _)
  exact congrArg Subtype.val he

theorem equiv_mul [IsAlgClosed F]
    (s t : Stabilizer W) :
    (equiv W (s*t)).val=
      (equiv W s).val+
        (equiv W t).val := by
  let S := Stabilizer W
  let E := equiv W
  have h1 : (E 1).val=0 := equiv_one W
  by_cases hs : s=1
  · rw [hs,one_mul]
    change (E t).val=(E 1).val+(E t).val
    rw [h1,zero_add]
  by_cases ht : t=1
  · rw [ht,mul_one]
    change (E s).val=(E s).val+(E 1).val
    rw [h1,add_zero]
  have hsq (u : S) : u*u=1 := trivialQuarticStabilizer_sq_one _ _
    (canonical_nonsingular W) u
  by_cases hst : s=t
  · rw [hst,hsq t]
    change (E 1).val=(E t).val+(E t).val
    rw [h1,←two_nsmul]
    exact (E t).property.symm
  have hmul1 : s*t≠1 := by
    intro h
    apply hst
    calc
      s=s*(t*t) := by rw [hsq t,mul_one]
      _=(s*t)*t := by group
      _=t := by rw [h,one_mul]
  have hmuls : s*t≠s := fun h=>ht (mul_left_cancel (h.trans (mul_one s).symm))
  have hmult : s*t≠t := fun h=>hs (mul_right_cancel (h.trans (one_mul t).symm))
  obtain ⟨hf,hcard⟩ := trivialQuarticStabilizer_card W.a₄ W.a₆
    (canonical_nonsingular W)
  let : Finite S := hf
  let : Fintype S := Fintype.ofFinite _
  have hfour : Fintype.card S=4 := by rw [←Nat.card_eq_fintype_card]; exact hcard
  let U : Finset S := {1,s,t,s*t}
  have hU : U.card=4 := by
    have h₀ : (1:S)∉({s,t,s*t}:Finset S) := by simp [Ne.symm hs,Ne.symm ht,Ne.symm hmul1]
    have h₁ : s∉({t,s*t}:Finset S) := by simp [hst,Ne.symm hmuls]
    have h₂ : t∉({s*t}:Finset S) := by simp [Ne.symm hmult]
    unfold U
    rw [Finset.card_insert_of_notMem h₀,Finset.card_insert_of_notMem h₁,
      Finset.card_insert_of_notMem h₂,Finset.card_singleton]
  have heU : U=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ,hfour,hU])
  let v : Torsion W := ⟨(E s).val+(E t).val,by
    rw [nsmul_add,(E s).property,(E t).property,add_zero]⟩
  let u : S := E.symm v
  have hu : (E u).val=(E s).val+(E t).val := congrArg Subtype.val (E.apply_symm_apply v)
  have hs0 : (E s).val≠0 := fun h=>hs (E.injective (Subtype.ext (h.trans h1.symm)))
  have ht0 : (E t).val≠0 := fun h=>ht (E.injective (Subtype.ext (h.trans h1.symm)))
  have hu1 : u≠1 := by
    intro h
    rw [h,h1] at hu
    have hneg : -(E s).val=(E t).val := neg_eq_iff_add_eq_zero.mpr hu.symm
    have hinv : -(E s).val=(E s).val := neg_eq_iff_add_eq_zero.mpr ((two_nsmul _).symm.trans (E s).property)
    exact hst (E.injective (Subtype.ext (hinv.symm.trans hneg)))
  have hus : u≠s := by
    intro h
    rw [h] at hu
    exact ht0 (add_left_cancel (hu.symm.trans (add_zero _).symm))
  have hut : u≠t := by
    intro h
    rw [h] at hu
    exact hs0 (add_right_cancel (hu.symm.trans (zero_add _).symm))
  have hmem : u∈U := heU.symm ▸ Finset.mem_univ u
  have hprod : u=s*t := by
    simpa [U,hu1,hus,hut] using hmem
  change (E (s*t)).val=(E s).val+(E t).val
  rw [←hprod,hu]


def rho (P : Torsion W) : PGL(Fin 2,F) := (equiv W).symm P |>.val.unop

theorem rho_injective : Function.Injective (rho W) := by
  intro P Q h
  exact (equiv W).symm.injective (Subtype.ext (unop_injective h))

theorem rho_zero : rho W ⟨0,by simp⟩ = 1 := by
  have h : (equiv W).symm (⟨0,by simp⟩ : Torsion W) = 1 :=
    (equiv W).injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext (equiv_one W).symm)
  rw [rho,h]
  rfl

theorem rho_fixes (P : Torsion W) : op (rho W P) • canonical W = canonical W :=
  ((equiv W).symm P).property

theorem rho_add [IsAlgClosed F] (P Q : Torsion W) :
    rho W ⟨P.val+Q.val,by rw [nsmul_add,P.property,Q.property,add_zero]⟩ =
      rho W P * rho W Q := by
  have h := equiv_mul W ((equiv W).symm Q) ((equiv W).symm P)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,add_comm] at h
  have he : (equiv W).symm (⟨P.val+Q.val,by rw [nsmul_add,P.property,Q.property,add_zero]⟩ : Torsion W) =
      (equiv W).symm Q * (equiv W).symm P :=
    (equiv W).injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext h.symm)
  rw [rho,he]
  rfl

def rootGL (r : F) (hr : r^3+W.a₄*r+W.a₆=0) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (quarticRootTranslation W.a₄ r) (by
    rw [quarticRootTranslation_det,neg_ne_zero]
    exact cubicRoot_derivative_ne_zero _ _ _ (canonical_nonsingular W) hr)

theorem rho_some (r : F) (hr : W.toAffine.Nonsingular r 0)
    (ht : 2 • (Affine.Point.some r 0 hr)=0) :
    rho W ⟨Affine.Point.some r 0 hr,ht⟩ =
      ProjGenLinGroup.mk (rootGL W r (by simpa [shortRhs] using (shortPoint_equation W r 0 hr).symm)) := by
  let g := rootGL W r (by simpa [shortRhs] using (shortPoint_equation W r 0 hr).symm)
  let s : Stabilizer W := ⟨op (ProjGenLinGroup.mk g),by
    change op (ProjGenLinGroup.mk g) • canonical W = canonical W
    rw [quarticProjective_smul_mk]
    exact quarticRootTranslation_fixes _ _ _ (canonical_nonsingular W) (by
      simpa [shortRhs] using (shortPoint_equation W r 0 hr).symm)⟩
  have h : equiv W s = ⟨Affine.Point.some r 0 hr,ht⟩ := by
    apply (branch_bijective W).1
    rw [equiv_branch]
    apply Subtype.ext
    change projectiveLineGLMap (quarticProjectiveRepresentative s.val.unop) (projectiveInfinity F)=projectiveAffine r
    rw [projectiveLineGLMap_eq_of_mk _ g (by rw [quarticProjectiveRepresentative_spec]; rfl)]
    rw [projectiveInfinity,projectiveLineGLMap_mk,projectiveAffine]
    apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
    refine ⟨1,?_⟩
    rw [one_smul]
    funext i
    fin_cases i <;> simp [g,rootGL,quarticRootTranslation,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  unfold rho
  rw [← h,Equiv.symm_apply_apply]
  rfl

end SelmerRank.QuarticPoint
