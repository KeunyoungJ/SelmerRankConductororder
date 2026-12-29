import SelmerRank.QuarticProjectiveAction

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

/-- The projective matrix associated with a nonzero two-torsion
branch point of the short Weierstrass model. -/
def quarticRootTranslation (A r : F) : Matrix (Fin 2) (Fin 2) F :=
  !![r,2*r^2+A;1,-r]

omit [CharZero F] in
theorem quarticRootTranslation_det (A r : F) :
    (quarticRootTranslation A r).det= -(3*r^2+A) := by
  rw [Matrix.det_fin_two]
  simp [quarticRootTranslation]
  ring

omit [CharZero F] in
theorem cubicRoot_derivative_ne_zero (A B r : F)
    (hn : (trivialQuartic A B).nonsingular) (hr : r^3+A*r+B=0) :
    3*r^2+A≠0 := by
  intro h
  have hA : A= -3*r^2 := by linear_combination h
  have hB : B=2*r^3 := by rw [hA] at hr; linear_combination hr
  apply hn
  change 4*(trivialQuartic A B).I^3-(trivialQuartic A B).J^2=0
  rw [(trivialQuartic_invariants A B).1,(trivialQuartic_invariants A B).2,hA,hB]
  ring

/-- The determinant-twisted action of the translation matrix fixes
the entire trivial quartic, with its original normalization. -/
theorem quarticRootTranslation_fixes (A B r : F)
    (hn : (trivialQuartic A B).nonsingular) (hr : r^3+A*r+B=0) :
    (trivialQuartic A B).transform (quarticRootTranslation A r)=trivialQuartic A B := by
  have hd := cubicRoot_derivative_ne_zero A B r hn hr
  have hB : B= -r^3-A*r := by linear_combination hr
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  have he : (trivialQuartic A B).eval (r*x+(2*r^2+A)*y) (x-r*y) =
      (3*r^2+A)^2*(trivialQuartic A B).eval x y := by
    rw [hB]
    simp [trivialQuartic,BinaryQuartic.eval]
    ring
  rw [BinaryQuartic.transform_eval,quarticRootTranslation_det]
  change (-(3*r^2+A))⁻¹^2 *
    (trivialQuartic A B).eval (r*x+(2*r^2+A)*y) (1*x+(-r)*y)=_
  rw [one_mul,neg_mul,←sub_eq_add_neg,he,←mul_assoc,←neg_inv,neg_sq,←mul_pow,
    inv_mul_cancel₀ hd,one_pow,one_mul]

/-- A stabilizer of the canonical quartic fixing its branch at infinity
is scalar. Comparing the x³y and x²y² coefficients removes both
parameters of the affine projectivity. -/
theorem trivialQuartic_stabilizer_fixes_infty (A B : F) (g : GL (Fin 2) F)
    (hfix : (trivialQuartic A B).transform g.val=trivialQuartic A B)
    (hinfty : projectiveLineGLMap g (projectiveInfinity F)=projectiveInfinity F) :
    ProjGenLinGroup.mk g=1 := by
  have h10 : g 1 0=0 := projectiveLineGLMap_infty_eq g hinfty
  have hdet : g.val.det=g 0 0*g 1 1 := by rw [Matrix.det_fin_two,h10,mul_zero,sub_zero]
  have hn : g 0 0*g 1 1≠0 := hdet ▸ g.det_ne_zero
  have ha : g 0 0≠0 := (mul_ne_zero_iff.mp hn).1
  have hd : g 1 1≠0 := (mul_ne_zero_iff.mp hn).2
  have h1 := congrArg BinaryQuartic.a₁ hfix
  have h2 := congrArg BinaryQuartic.a₂ hfix
  simp only [BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,
    trivialQuartic,h10,hdet,zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),
    mul_zero,zero_mul,zero_add,add_zero] at h1 h2
  field_simp [ha,hd] at h1 h2
  have h00 : g 0 0=g 1 1 := h1
  have h01 : g 0 1=0 := by
    linear_combination h2/12
  let a := Units.mk0 (g 1 1) hd
  have hg : g=GeneralLinearGroup.scalar (Fin 2) a := by
    apply Units.ext
    ext i j
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [a,h00,h01,h10]
  rw [hg,mk_scalar]


omit [CharZero F] in
theorem projectiveLineGLMap_eq_of_mk (g h : GL (Fin 2) F)
    (he : ProjGenLinGroup.mk g=ProjGenLinGroup.mk h) (p : ProjectiveLinePoint F) :
    projectiveLineGLMap g p=projectiveLineGLMap h p := by
  obtain ⟨t,ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  rw [←ht,projectiveLineGLMap_mul]
  congr 1
  rw [←p.mk_rep,projectiveLineGLMap_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨(t:F)⁻¹,?_⟩
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_const_mulVec,
    smul_smul,inv_mul_cancel₀ t.ne_zero,one_smul]

def trivialQuarticStabilizerRoot (A B : F)
    (s : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic A B)) :
    (trivialQuartic A B).projectiveRoots :=
  let g := quarticProjectiveRepresentative s.val.unop
  ⟨projectiveLineGLMap g (projectiveInfinity F),by
    have h : (trivialQuartic A B).transform g.val=trivialQuartic A B := s.property
    rw [←(trivialQuartic A B).mem_projectiveRoots_transform g, h,
      BinaryQuartic.mem_projectiveRoots_infinity]
    rfl⟩

/-- Every projective stabilizer is uniquely determined by its image
of infinity, and each branch point occurs. -/
theorem trivialQuarticStabilizerRoot_bijective (A B : F)
    (hn : (trivialQuartic A B).nonsingular) :
    Function.Bijective (trivialQuarticStabilizerRoot A B) := by
  constructor
  · intro s t he
    let g := quarticProjectiveRepresentative s.val.unop
    let h := quarticProjectiveRepresentative t.val.unop
    have hg : (trivialQuartic A B).transform g.val=trivialQuartic A B := s.property
    have hh : (trivialQuartic A B).transform h.val=trivialQuartic A B := t.property
    have hhi : (trivialQuartic A B).transform (h⁻¹).val=trivialQuartic A B := by
      calc
        _ = ((trivialQuartic A B).transform h.val).transform (h⁻¹).val := congrArg (fun f=>f.transform (h⁻¹).val) hh.symm
        _ = (trivialQuartic A B).transform (h*h⁻¹).val := BinaryQuartic.transform_mul _ _ _
        _ = _ := by rw [mul_inv_cancel]; exact BinaryQuartic.transform_one (trivialQuartic A B)
    have hf : (trivialQuartic A B).transform (h⁻¹*g).val=trivialQuartic A B := by
      change (trivialQuartic A B).transform ((h⁻¹).val*g.val)=_
      rw [←BinaryQuartic.transform_mul,hhi,hg]
    have he' : projectiveLineGLMap g (projectiveInfinity F)=projectiveLineGLMap h (projectiveInfinity F) :=
      congrArg Subtype.val he
    have hi : projectiveLineGLMap (h⁻¹*g) (projectiveInfinity F)=projectiveInfinity F := by
      rw [projectiveLineGLMap_mul,he',←projectiveLineGLMap_mul,inv_mul_cancel,projectiveLineGLMap_one]
    have hm := trivialQuartic_stabilizer_fixes_infty A B (h⁻¹*g) hf hi
    rw [map_mul,map_inv,inv_mul_eq_one,quarticProjectiveRepresentative_spec,quarticProjectiveRepresentative_spec] at hm
    exact Subtype.ext (unop_injective hm.symm)
  · intro p
    rcases projectivePoint_eq_infinity_or_affine p.val with hp|⟨r,hp⟩
    · let s : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic A B) := 1
      refine ⟨s,Subtype.ext ?_⟩
      rw [hp]
      change projectiveLineGLMap (quarticProjectiveRepresentative s.val.unop) (projectiveInfinity F)=_
      rw [projectiveLineGLMap_eq_of_mk _ (1 : GL (Fin 2) F) (by
        rw [quarticProjectiveRepresentative_spec,map_one]; rfl),projectiveLineGLMap_one]
    · have hr : r^3+A*r+B=0 := by
        have h := p.property
        rw [hp,trivialQuartic_mem_affine,Multiset.mem_toFinset,
          Polynomial.mem_roots (cubicRootsPoly_ne_zero A B)] at h
        change (cubicRootsPoly A B).eval r=0 at h
        rwa [cubicRootsPoly_eval] at h
      let g := GeneralLinearGroup.mkOfDetNeZero (quarticRootTranslation A r) (by
        rw [quarticRootTranslation_det,neg_ne_zero]
        exact cubicRoot_derivative_ne_zero A B r hn hr)
      let s : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic A B) :=
        ⟨op (ProjGenLinGroup.mk g),by
          change op (ProjGenLinGroup.mk g) • trivialQuartic A B=trivialQuartic A B
          rw [quarticProjective_smul_mk]
          exact quarticRootTranslation_fixes A B r hn hr⟩
      refine ⟨s,Subtype.ext ?_⟩
      rw [hp]
      change projectiveLineGLMap (quarticProjectiveRepresentative s.val.unop) (projectiveInfinity F)=_
      rw [projectiveLineGLMap_eq_of_mk _ g (by rw [quarticProjectiveRepresentative_spec]; rfl)]
      rw [projectiveInfinity,projectiveLineGLMap_mk,projectiveAffine]
      apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
      refine ⟨1,?_⟩
      rw [one_smul]
      funext i
      fin_cases i <;> simp [g,quarticRootTranslation,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem trivialQuarticStabilizer_card [IsAlgClosed F] (A B : F)
    (hn : (trivialQuartic A B).nonsingular) :
    Finite (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic A B)) ∧
      Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic A B))=4 := by
  obtain ⟨hf,hcard⟩ := trivialQuarticRoots_card A B hn
  let e := Equiv.ofBijective _ (trivialQuarticStabilizerRoot_bijective A B hn)
  exact ⟨Finite.of_injective e e.injective,(Nat.card_congr e).trans hcard⟩


omit [CharZero F] in
theorem quarticRootTranslation_sq (A r : F) :
    quarticRootTranslation A r*quarticRootTranslation A r=
      (3*r^2+A) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarticRootTranslation,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem trivialQuarticStabilizerRoot_one (A B : F) :
    (trivialQuarticStabilizerRoot A B 1).val=projectiveInfinity F := by
  change projectiveLineGLMap (quarticProjectiveRepresentative 1) (projectiveInfinity F)=_
  rw [projectiveLineGLMap_eq_of_mk _ (1 : GL (Fin 2) F)
    (by rw [quarticProjectiveRepresentative_spec,map_one]),projectiveLineGLMap_one]

/-- Every canonical stabilizer has order dividing two. The nonidentity
element taking infinity to r is represented by the explicit root
translation, whose square is scalar. -/
theorem trivialQuarticStabilizer_sq_one (A B : F) (hn : (trivialQuartic A B).nonsingular)
    (s : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic A B)) : s*s=1 := by
  let p := trivialQuarticStabilizerRoot A B s
  rcases projectivePoint_eq_infinity_or_affine p.val with hp|⟨r,hp⟩
  · have hs : s=1 := (trivialQuarticStabilizerRoot_bijective A B hn).1
      (Subtype.ext (hp.trans (trivialQuarticStabilizerRoot_one A B).symm))
    rw [hs,mul_one]
  · have hr := p.property
    rw [hp,trivialQuartic_mem_affine,Multiset.mem_toFinset,
      Polynomial.mem_roots (cubicRootsPoly_ne_zero A B)] at hr
    change (cubicRootsPoly A B).eval r=0 at hr
    rw [cubicRootsPoly_eval] at hr
    have hd := cubicRoot_derivative_ne_zero A B r hn hr
    let g := GeneralLinearGroup.mkOfDetNeZero (quarticRootTranslation A r) (by
      rw [quarticRootTranslation_det,neg_ne_zero]; exact hd)
    let t : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (trivialQuartic A B) :=
      ⟨op (ProjGenLinGroup.mk g),by
        change op (ProjGenLinGroup.mk g) • trivialQuartic A B=trivialQuartic A B
        rw [quarticProjective_smul_mk]
        exact quarticRootTranslation_fixes A B r hn hr⟩
    have ht : (trivialQuarticStabilizerRoot A B t).val=projectiveAffine r := by
      change projectiveLineGLMap (quarticProjectiveRepresentative t.val.unop) (projectiveInfinity F)=_
      rw [projectiveLineGLMap_eq_of_mk _ g (by rw [quarticProjectiveRepresentative_spec]; rfl)]
      rw [projectiveInfinity,projectiveLineGLMap_mk,projectiveAffine]
      apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
      refine ⟨1,?_⟩
      rw [one_smul]
      funext i
      fin_cases i <;> simp [g,quarticRootTranslation,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have hs : s=t := (trivialQuarticStabilizerRoot_bijective A B hn).1 (Subtype.ext (hp.trans ht.symm))
    rw [hs]
    apply Subtype.ext
    change op (ProjGenLinGroup.mk g)*op (ProjGenLinGroup.mk g)=1
    rw [←MulOpposite.op_mul,←map_mul]
    let u := Units.mk0 (3*r^2+A) hd
    have he : g*g=GeneralLinearGroup.scalar (Fin 2) u := by
      apply Units.ext
      change quarticRootTranslation A r*quarticRootTranslation A r=_
      rw [quarticRootTranslation_sq,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
      ext i j
      simp [u,Matrix.one_apply,Matrix.diagonal_apply]
    rw [he,mk_scalar]
    rfl

end SelmerRank
