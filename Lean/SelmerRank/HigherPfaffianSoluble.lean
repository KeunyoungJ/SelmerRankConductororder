import SelmerRank.HigherFixedPoint
import SelmerRank.HigherPfaffianForm
import SelmerRank.HigherPfaffianRestriction

/-! Local Kummer conditions give points on the rational model obtained
by descent. The stable line used in the global split need not lie on
the curve. The points here use the local division points instead. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Matrix WeierstrassCurve NumberField
open scoped Classical MatrixGroups NumberField
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

section

variable {F : Type} [Field F] [CharZero F]
local notation "L" => AlgebraicClosure F

theorem pfaffian_projective_descent (x : Fin 50 → F) (u : Fin 5 → L) (hu : u ≠ 0)
    (hp : HigherLocalModels.pointFive (algebraMap F L ∘ x) u)
    (h : ∀ σ : GaloisAut F, ∃ c : L, c ≠ 0 ∧ σ.toRingHom ∘ u = c • u) :
    HigherLocalModels.solubleFive x := by
  obtain ⟨v,hv,a,_,ha⟩ := fixed_projective_point u hu h
  refine ⟨v,hv,(pfaffian_point_map (algebraMap F L) x v).mp ?_⟩
  rw [ha]
  unfold HigherLocalModels.pointFive pfaffianCurvePoint at hp ⊢
  rw [show pfaffianEvaluation _ (a • u) = _ from pfaffian_form_smul (algebraMap F L ∘ x) u a]
  simp only [Matrix.smul_apply,smul_eq_mul,pfaffianFour,pfaffianForm] at hp ⊢
  rcases hp with ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨by linear_combination a^2*h₁,by linear_combination a^2*h₂,
    by linear_combination a^2*h₃,by linear_combination a^2*h₄,by linear_combination a^2*h₅⟩

open PfaffianWeilGroup
variable {E M : Type} [Field E] [Field M]

omit [CharZero F] in
theorem pfaffian_lift_comp (φ : F →+* E) (ψ : E →+* M) (g : GroupFive F) :
    liftGroup ψ (liftGroup φ g) = liftGroup (ψ.comp φ) g := by
  obtain ⟨u,rfl⟩ := project_surjective g
  apply congrArg project
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    ext i j
    rfl
  · apply Units.ext
    ext i j
    rfl

omit [CharZero F] in
theorem pfaffian_moved_eq {g : GroupFive F} {u v z : Fin 5 → F}
    (h : MovesFive g u v) (h' : MovesFive g u z) : ∃ a : F, a ≠ 0 ∧ v = a • z := by
  have e := moves_five_mul h' (moves_five_inv h)
  rw [mul_inv_cancel] at e
  exact moves_five_one e

end

variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E] [Algebra K E]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E)
local notation "A" => (W⁄(AlgebraicClosure K))
local notation "B" => (W⁄(AlgebraicClosure E))
local notation "φ" => algebraMap E (AlgebraicClosure E)

theorem pfaffian_local_translate (c : TorsionCocycle W 5) (x : Fin 50 → K)
    (t : GroupFive (AlgebraicClosure K)) (ht : Transporter (actualTranslationFive W) c x t) :
    liftGroup i.toRingHom t • SectionKernel.pfaffianSection (B).a₄ (B).a₆ =
      φ ∘ (algebraMap K E ∘ x) := by
  have he := PfaffianAdelicAction.smul_map i.toRingHom t (SectionKernel.pfaffianSection (A).a₄ (A).a₆)
  rw [pfaffian_section_extension W i,show t • SectionKernel.pfaffianSection (A).a₄ (A).a₆ = algebraMap K (AlgebraicClosure K) ∘ x from ht.1] at he
  refine he.symm.trans (funext fun j => ?_)
  exact (i.commutes (x j)).trans (IsScalarTower.algebraMap_apply K E (AlgebraicClosure E) (x j))

omit [CharZero E] in
theorem pfaffian_local_twist (c : TorsionCocycle W 5) (x : Fin 50 → K)
    (t : GroupFive (AlgebraicClosure K)) (ht : Transporter (actualTranslationFive W) c x t)
    (σ : GaloisAut E) :
    liftGroup σ.toRingHom (liftGroup i.toRingHom t) =
      liftGroup i.toRingHom t * liftGroup i.toRingHom (pfaffianCocycle W c (restriction i σ)) := by
  rw [pfaffian_lift_comp,show σ.toRingHom.comp i.toRingHom =
      i.toRingHom.comp (restriction i σ).toRingHom from RingHom.ext fun z => (restriction_commutes i σ z).symm,
    ←pfaffian_lift_comp,show liftGroup (restriction i σ).toRingHom t = t * pfaffianCocycle W c (restriction i σ)
      from ht.2 _,map_mul]

theorem pfaffian_local_soluble (c : TorsionCocycle W 5) (h : LocalKummerCondition W i c)
    (x : Fin 50 → K) (t : GroupFive (AlgebraicClosure K)) (ht : Transporter (actualTranslationFive W) c x t) :
    HigherLocalModels.solubleFive (algebraMap K E ∘ x) := by
  obtain ⟨Q,_,hQ⟩ := h
  let g := liftGroup i.toRingHom t
  let y := pfaffianPoint B (-Q)
  obtain ⟨u,hu⟩ := moves_five_exists g y
  have hp := moves_five_point hu _ (pfaffian_point_mem B (-Q))
  rw [show g • _ = _ from pfaffian_local_translate W i c x t ht] at hp
  refine pfaffian_projective_descent _ u (moves_five_nonzero hu (pfaffian_point_nonzero B _)) hp (fun σ => ?_)
  have hσ := moves_five_map σ.toRingHom hu
  rw [show liftGroup σ.toRingHom g = g * _ from pfaffian_local_twist W i c x t ht σ] at hσ
  exact pfaffian_moved_eq hσ (moves_five_mul hu (pfaffian_restriction_moves W i c Q hQ σ))

theorem pfaffian_global_models [NumberField K] (hP : StableLineInput K 5)
    (c : TorsionCocycle W 5)
    (h : (∀ v : FinitePrime K, LocalKummerCondition W (finitePlaceEmbedding v) c) ∧
      (∀ v : InfinitePlace K, LocalKummerCondition W (infinitePlaceEmbedding v) c)) :
    ∃ (x : Fin 50 → K) (t : GroupFive (AlgebraicClosure K)),
      Transporter (actualTranslationFive W) c x t ∧
      (∀ v : FinitePrime K, HigherLocalModels.solubleFive (WeilPairAdmissible.model x v)) ∧
      (∀ v : InfinitePlace K, HigherLocalModels.solubleFive (embed x v)) := by
  obtain ⟨x,t,ht⟩ := pfaffian_global_transporter W hP c h
  refine ⟨x,t,ht,fun v => pfaffian_local_soluble W _ c (h.1 v) x t ht,fun v => ?_⟩
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact pfaffian_local_soluble W _ c (h.2 v) x t ht

end SelmerRank.HigherSiegel
