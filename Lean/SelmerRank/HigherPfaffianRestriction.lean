import SelmerRank.HigherPfaffianGalois
import SelmerRank.HigherStableLift

/-! Restrict the degree-five translation action to an arbitrary
extension of the ground field. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E] [Algebra K E]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E)
local notation "A" => (W⁄(AlgebraicClosure K))
local notation "B" => (W⁄(AlgebraicClosure E))

omit [W.IsShortNF] [W.IsElliptic] [CharZero K] [CharZero E] in
theorem pfaffian_point_extension (P : GeometricPoints W) :
    i.toRingHom ∘ pfaffianPoint A P = pfaffianPoint B (extensionPointMap W i P) := by
  cases P with
  | zero =>
    change i.toRingHom ∘ ![0,0,0,0,1] = ![0,0,0,0,1]
    funext j
    fin_cases j <;> simp
  | some x y h =>
    change i.toRingHom ∘ ![1,x,y,x^2,x*y] = ![1,i x,i y,(i x)^2,i x*i y]
    funext j
    fin_cases j <;> simp

omit [W.IsShortNF] [W.IsElliptic] [CharZero K] [CharZero E] in
theorem pfaffian_section_extension :
    i.toRingHom ∘ SectionKernel.pfaffianSection (A).a₄ (A).a₆ =
      SectionKernel.pfaffianSection (B).a₄ (B).a₆ := by
  rw [show i.toRingHom ∘ _ = _ from pfaffianSection_map i.toRingHom (A).a₄ (A).a₆]
  change SectionKernel.pfaffianSection (i (algebraMap K _ W.a₄)) (i (algebraMap K _ W.a₆)) = _
  rw [i.commutes,i.commutes]
  rfl

theorem pfaffian_rho_extension (P : GeometricTorsion W 5) :
    liftGroup i.toRingHom (pfaffianRho A P).val = (pfaffianRho B ⟨extensionPointMap W i P.val,
      by rw [←map_nsmul,P.property,map_zero]⟩).val := by
  let a := pfaffianRho A P
  let b : PfaffianStab B := ⟨liftGroup i.toRingHom a.val,by
    have e := PfaffianAdelicAction.smul_map i.toRingHom a.val (SectionKernel.pfaffianSection (A).a₄ (A).a₆)
    rw [a.property,pfaffian_section_extension W i] at e
    exact e.symm⟩
  have h := moves_five_map i.toRingHom (pfaffian_rho_motion A P 0)
  rw [add_zero,pfaffian_point_extension W i,pfaffian_point_extension W i,map_zero] at h
  let R : {x : (B).toAffine.Point // 5 • x = 0} :=
    ⟨extensionPointMap W i P.val,by rw [←map_nsmul,P.property,map_zero]⟩
  have h' := pfaffian_rho_motion B R 0
  rw [add_zero] at h'
  exact congrArg Subtype.val (pfaffian_stab_unique B b (pfaffianRho B R) _ h h')

def pfaffianCocycle (c : TorsionCocycle W 5) (σ : GaloisAut K) :=
  (pfaffianRho A ⟨c.val σ,c.torsion σ⟩).val

theorem pfaffian_cocycle_lc (c : TorsionCocycle W 5) : IsLocallyConstant (pfaffianCocycle W c) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  exact (c.locallyConstant.eventually_eq σ).mono fun τ h =>
    congrArg (fun z => (pfaffianRho A z).val) (Subtype.ext h)

theorem pfaffian_cocycle_mul (c : TorsionCocycle W 5) (σ τ : GaloisAut K) :
    pfaffianCocycle W c (σ*τ) = pfaffianCocycle W c σ * liftGroup σ.toRingHom (pfaffianCocycle W c τ) := by
  unfold pfaffianCocycle
  rw [pfaffian_rho_galois W,←pfaffian_rho_add W]
  exact congrArg (fun z => (pfaffianRho A z).val) (Subtype.ext (c.cocycle σ τ))

def pfaffianProjective (c : TorsionCocycle W 5) :=
  secondProjective 5 5 2 1 (-2) (by decide) ∘ pfaffianCocycle W c

theorem pfaffian_restriction_moves (c : TorsionCocycle W 5) (Q : ExtensionGeometricPoints (L:=E) W)
    (h : ∀ σ, extensionPointMap W i (c.val (restriction i σ)) = extensionGaloisMap W σ Q - Q)
    (σ : GaloisAut E) : MovesFive (liftGroup i.toRingHom (pfaffianCocycle W c (restriction i σ)))
      (σ.toRingHom ∘ pfaffianPoint B (-Q)) (pfaffianPoint B (-Q)) := by
  have e : σ.toRingHom ∘ pfaffianPoint B (-Q) = pfaffianPoint B (-(extensionGaloisMap W σ Q)) := by
    rw [←map_neg]
    generalize -Q = R
    cases R with
    | zero =>
      change σ.toRingHom ∘ ![0,0,0,0,1] = ![0,0,0,0,1]
      funext j
      fin_cases j <;> simp
    | some x y h' =>
      change σ.toRingHom ∘ ![1,x,y,x^2,x*y] = ![1,σ x,σ y,(σ x)^2,σ x*σ y]
      funext j
      fin_cases j <;> simp
  rw [e,pfaffianCocycle,pfaffian_rho_extension W i]
  have hm := pfaffian_rho_motion B
    ⟨extensionPointMap W i (c.val (restriction i σ)),by rw [←map_nsmul,c.torsion,map_zero]⟩
    (-(extensionGaloisMap W σ Q))
  have he : extensionPointMap W i (c.val (restriction i σ)) + -(extensionGaloisMap W σ Q) = -Q := by
    rw [h]
    abel
  exact (congrArg (fun y => MovesFive _ _ (pfaffianPoint B y)) he).mp hm

theorem pfaffian_restriction_line (c : TorsionCocycle W 5) (h : LocalKummerCondition W i c) :
    StableLine 5 (projectiveRestriction i 5 (pfaffianProjective W c)) := by
  obtain ⟨Q,_,hQ⟩ := h
  refine ⟨pfaffianPoint B (-Q),pfaffian_point_nonzero _ _,fun σ => ?_⟩
  obtain ⟨a,ha,r,hr,e⟩ := pfaffian_restriction_moves W i c Q hQ σ
  refine ⟨a.val.2,?_,Units.mk0 r hr,e⟩
  unfold projectiveRestriction pfaffianProjective
  rw [Function.comp_apply,←second_projective_map]
  change secondProjective 5 5 2 1 (-2) (by decide) (project a) =
    secondProjective 5 5 2 1 (-2) (by decide) (liftGroup i.toRingHom (pfaffianCocycle W c (restriction i σ)))
  rw [ha]

theorem pfaffian_global_split [NumberField K] (hP : StableLineInput K 5)
    (c : TorsionCocycle W 5)
    (h : (∀ v : FinitePrime K, LocalKummerCondition W (finitePlaceEmbedding v) c) ∧
      (∀ v : NumberField.InfinitePlace K, LocalKummerCondition W (infinitePlaceEmbedding v) c)) :
    ∃ t : GroupFive (AlgebraicClosure K), ∀ σ, liftGroup σ.toRingHom t = t * pfaffianCocycle W c σ := by
  refine central_split 5 5 2 1 (-2) (by decide) (by decide) 1 2 (by decide)
    (pfaffianCocycle W c) (pfaffian_cocycle_lc W c) (pfaffian_cocycle_mul W c) ?_
  refine hP (pfaffianProjective W c) ((pfaffian_cocycle_lc W c).comp _) ?_
    (fun v => pfaffian_restriction_line W _ c (h.1 v)) (fun v => by
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact pfaffian_restriction_line W _ c (h.2 v))
  intro σ τ
  unfold pfaffianProjective
  rw [Function.comp_apply,pfaffian_cocycle_mul,map_mul]
  exact congrArg (_ * ·) (second_projective_map 5 5 2 1 (-2) (by decide) σ.toRingHom _)

theorem pfaffian_global_transporter [NumberField K] (hP : StableLineInput K 5)
    (c : TorsionCocycle W 5)
    (h : (∀ v : FinitePrime K, LocalKummerCondition W (finitePlaceEmbedding v) c) ∧
      (∀ v : NumberField.InfinitePlace K, LocalKummerCondition W (infinitePlaceEmbedding v) c)) :
    ∃ (x : Fin 50 → K) (t : GroupFive (AlgebraicClosure K)),
      Transporter (actualTranslationFive W) c x t := by
  obtain ⟨t,ht⟩ := pfaffian_global_split W hP c h
  let v := SectionKernel.pfaffianSection (A).a₄ (A).a₆
  have hx (j : Fin 50) : ∃ z : K, algebraMap K (AlgebraicClosure K) z = (t • v) j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have he := PfaffianAdelicAction.smul_map σ.toRingHom t v
    rw [show σ.toRingHom ∘ v = v from pfaffian_section_galois W σ,ht,mul_smul,
      show pfaffianCocycle W c σ • v = v from (pfaffianRho A ⟨c.val σ,c.torsion σ⟩).property] at he
    exact congrFun he j
  choose x hx using hx
  exact ⟨x,t,(funext hx).symm,ht⟩

end SelmerRank.HigherSiegel
