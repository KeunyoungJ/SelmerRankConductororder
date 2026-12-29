import SelmerRank.HigherQuadricGalois
import SelmerRank.HigherStableLift

/-! Restrict the degree-four translation action to an arbitrary
extension of the ground field. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E] [Algebra K E]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E)
local notation "A" => (W⁄(AlgebraicClosure K))
local notation "B" => (W⁄(AlgebraicClosure E))

omit [W.IsShortNF] [W.IsElliptic] [CharZero K] [CharZero E] in
theorem quadric_point_extension (P : GeometricPoints W) :
    i.toRingHom ∘ quadricPoint A P = quadricPoint B (extensionPointMap W i P) := by
  cases P with
  | zero =>
    change i.toRingHom ∘ ![0,0,0,1] = ![0,0,0,1]
    funext j
    fin_cases j <;> simp
  | some x y h =>
    change i.toRingHom ∘ ![1,x,y,x^2] = ![1,i x,i y,(i x)^2]
    funext j
    fin_cases j <;> simp

omit [W.IsShortNF] [W.IsElliptic] [CharZero K] [CharZero E] in
theorem quadric_section_extension :
    i.toRingHom ∘ SectionKernel.quadricSection (A).a₄ (A).a₆ =
      SectionKernel.quadricSection (B).a₄ (B).a₆ := by
  rw [show i.toRingHom ∘ _ = _ from quadricSection_map i.toRingHom (A).a₄ (A).a₆]
  change SectionKernel.quadricSection (i (algebraMap K _ W.a₄)) (i (algebraMap K _ W.a₆)) = _
  rw [i.commutes,i.commutes]
  rfl

theorem quadric_rho_extension (P : GeometricTorsion W 4) :
    liftGroup i.toRingHom (quadricRho A P).val = (quadricRho B ⟨extensionPointMap W i P.val,
      by rw [←map_nsmul,P.property,map_zero]⟩).val := by
  let a := quadricRho A P
  let b : QuadricStab B := ⟨liftGroup i.toRingHom a.val,by
    have e := QuadricAdelicAction.smul_map i.toRingHom a.val (SectionKernel.quadricSection (A).a₄ (A).a₆)
    rw [a.property,quadric_section_extension W i] at e
    exact e.symm⟩
  have h := moves_four_map i.toRingHom (quadric_rho_motion A P 0)
  rw [add_zero,quadric_point_extension W i,quadric_point_extension W i,map_zero] at h
  let R : {x : (B).toAffine.Point // 4 • x = 0} :=
    ⟨extensionPointMap W i P.val,by rw [←map_nsmul,P.property,map_zero]⟩
  have h' := quadric_rho_motion B R 0
  rw [add_zero] at h'
  exact congrArg Subtype.val (quadric_stab_unique B b (quadricRho B R) _ h h')

def quadricCocycle (c : TorsionCocycle W 4) (σ : GaloisAut K) :=
  (quadricRho A ⟨c.val σ,c.torsion σ⟩).val

theorem quadric_cocycle_lc (c : TorsionCocycle W 4) : IsLocallyConstant (quadricCocycle W c) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  exact (c.locallyConstant.eventually_eq σ).mono fun τ h =>
    congrArg (fun z => (quadricRho A z).val) (Subtype.ext h)

theorem quadric_cocycle_mul (c : TorsionCocycle W 4) (σ τ : GaloisAut K) :
    quadricCocycle W c (σ*τ) = quadricCocycle W c σ * liftGroup σ.toRingHom (quadricCocycle W c τ) := by
  unfold quadricCocycle
  rw [quadric_rho_galois W,←quadric_rho_add W]
  exact congrArg (fun z => (quadricRho A z).val) (Subtype.ext (c.cocycle σ τ))

def quadricProjective (c : TorsionCocycle W 4) :=
  secondProjective 2 4 1 (-2) 1 (by decide) ∘ quadricCocycle W c

theorem quadric_restriction_moves (c : TorsionCocycle W 4) (Q : ExtensionGeometricPoints (L:=E) W)
    (h : ∀ σ, extensionPointMap W i (c.val (restriction i σ)) = extensionGaloisMap W σ Q - Q)
    (σ : GaloisAut E) : MovesFour (liftGroup i.toRingHom (quadricCocycle W c (restriction i σ)))
      (σ.toRingHom ∘ quadricPoint B (-Q)) (quadricPoint B (-Q)) := by
  have e : σ.toRingHom ∘ quadricPoint B (-Q) = quadricPoint B (-(extensionGaloisMap W σ Q)) := by
    rw [←map_neg]
    generalize -Q = R
    cases R with
    | zero =>
      change σ.toRingHom ∘ ![0,0,0,1] = ![0,0,0,1]
      funext j
      fin_cases j <;> simp
    | some x y h' =>
      change σ.toRingHom ∘ ![1,x,y,x^2] = ![1,σ x,σ y,(σ x)^2]
      funext j
      fin_cases j <;> simp
  rw [e,quadricCocycle,quadric_rho_extension W i]
  have hm := quadric_rho_motion B
    ⟨extensionPointMap W i (c.val (restriction i σ)),by rw [←map_nsmul,c.torsion,map_zero]⟩
    (-(extensionGaloisMap W σ Q))
  have he : extensionPointMap W i (c.val (restriction i σ)) + -(extensionGaloisMap W σ Q) = -Q := by
    rw [h]
    abel
  exact (congrArg (fun y => MovesFour _ _ (quadricPoint B y)) he).mp hm

theorem quadric_restriction_line (c : TorsionCocycle W 4) (h : LocalKummerCondition W i c) :
    StableLine 4 (projectiveRestriction i 4 (quadricProjective W c)) := by
  obtain ⟨Q,_,hQ⟩ := h
  refine ⟨quadricPoint B (-Q),quadric_point_nonzero _ _,fun σ => ?_⟩
  obtain ⟨a,ha,r,hr,e⟩ := quadric_restriction_moves W i c Q hQ σ
  refine ⟨a.val.2,?_,Units.mk0 r hr,e⟩
  unfold projectiveRestriction quadricProjective
  rw [Function.comp_apply,←second_projective_map]
  change secondProjective 2 4 1 (-2) 1 (by decide) (project a) =
    secondProjective 2 4 1 (-2) 1 (by decide) (liftGroup i.toRingHom (quadricCocycle W c (restriction i σ)))
  rw [ha]

theorem quadric_global_split [NumberField K] (hP : StableLineInput K 4)
    (c : TorsionCocycle W 4)
    (h : (∀ v : FinitePrime K, LocalKummerCondition W (finitePlaceEmbedding v) c) ∧
      (∀ v : NumberField.InfinitePlace K, LocalKummerCondition W (infinitePlaceEmbedding v) c)) :
    ∃ t : GroupFour (AlgebraicClosure K), ∀ σ, liftGroup σ.toRingHom t = t * quadricCocycle W c σ := by
  refine central_split 2 4 1 (-2) 1 (by decide) (by decide) 0 1 (by decide)
    (quadricCocycle W c) (quadric_cocycle_lc W c) (quadric_cocycle_mul W c) ?_
  refine hP (quadricProjective W c) ((quadric_cocycle_lc W c).comp _) ?_
    (fun v => quadric_restriction_line W _ c (h.1 v)) (fun v => by
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact quadric_restriction_line W _ c (h.2 v))
  intro σ τ
  unfold quadricProjective
  rw [Function.comp_apply,quadric_cocycle_mul,map_mul]
  exact congrArg (_ * ·) (second_projective_map 2 4 1 (-2) 1 (by decide) σ.toRingHom _)

theorem quadric_global_transporter [NumberField K] (hP : StableLineInput K 4)
    (c : TorsionCocycle W 4)
    (h : (∀ v : FinitePrime K, LocalKummerCondition W (finitePlaceEmbedding v) c) ∧
      (∀ v : NumberField.InfinitePlace K, LocalKummerCondition W (infinitePlaceEmbedding v) c)) :
    ∃ (x : Fin 20 → K) (t : GroupFour (AlgebraicClosure K)),
      Transporter (actualTranslationFour W) c x t := by
  obtain ⟨t,ht⟩ := quadric_global_split W hP c h
  let v := SectionKernel.quadricSection (A).a₄ (A).a₆
  have hx (j : Fin 20) : ∃ z : K, algebraMap K (AlgebraicClosure K) z = (t • v) j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have he := QuadricAdelicAction.smul_map σ.toRingHom t v
    rw [show σ.toRingHom ∘ v = v from quadric_section_galois W σ,ht,mul_smul,
      show quadricCocycle W c σ • v = v from (quadricRho A ⟨c.val σ,c.torsion σ⟩).property] at he
    exact congrFun he j
  choose x hx using hx
  exact ⟨x,t,(funext hx).symm,ht⟩

end SelmerRank.HigherSiegel
