import SelmerRank.HigherFixedPoint
import SelmerRank.HigherQuadricRestriction

/-! Local Kummer conditions give points on the rational model obtained
by descent. The stable line used in the global split need not lie on
the curve. The points here use the local division points instead. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Matrix WeierstrassCurve NumberField
open scoped Classical MatrixGroups NumberField
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E] [Algebra K E]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E)
local notation "A" => (W⁄(AlgebraicClosure K))
local notation "B" => (W⁄(AlgebraicClosure E))
local notation "φ" => algebraMap E (AlgebraicClosure E)

theorem quadric_local_translate (c : TorsionCocycle W 4) (x : Fin 20 → K)
    (t : GroupFour (AlgebraicClosure K)) (ht : Transporter (actualTranslationFour W) c x t) :
    liftGroup i.toRingHom t • SectionKernel.quadricSection (B).a₄ (B).a₆ =
      φ ∘ (algebraMap K E ∘ x) := by
  have he := QuadricAdelicAction.smul_map i.toRingHom t (SectionKernel.quadricSection (A).a₄ (A).a₆)
  rw [quadric_section_extension W i,show t • SectionKernel.quadricSection (A).a₄ (A).a₆ = algebraMap K (AlgebraicClosure K) ∘ x from ht.1] at he
  refine he.symm.trans (funext fun j => ?_)
  exact (i.commutes (x j)).trans (IsScalarTower.algebraMap_apply K E (AlgebraicClosure E) (x j))

omit [CharZero E] in
theorem quadric_local_twist (c : TorsionCocycle W 4) (x : Fin 20 → K)
    (t : GroupFour (AlgebraicClosure K)) (ht : Transporter (actualTranslationFour W) c x t)
    (σ : GaloisAut E) :
    liftGroup σ.toRingHom (liftGroup i.toRingHom t) =
      liftGroup i.toRingHom t * liftGroup i.toRingHom (quadricCocycle W c (restriction i σ)) := by
  rw [quadric_lift_comp,show σ.toRingHom.comp i.toRingHom =
      i.toRingHom.comp (restriction i σ).toRingHom from RingHom.ext fun z => (restriction_commutes i σ z).symm,
    ←quadric_lift_comp,show liftGroup (restriction i σ).toRingHom t = t * quadricCocycle W c (restriction i σ)
      from ht.2 _,map_mul]

theorem quadric_local_soluble (c : TorsionCocycle W 4) (h : LocalKummerCondition W i c)
    (x : Fin 20 → K) (t : GroupFour (AlgebraicClosure K)) (ht : Transporter (actualTranslationFour W) c x t) :
    HigherLocalModels.solubleFour (algebraMap K E ∘ x) := by
  obtain ⟨Q,_,hQ⟩ := h
  let g := liftGroup i.toRingHom t
  let y := quadricPoint B (-Q)
  obtain ⟨u,hu⟩ := moves_four_exists g y
  have hp := moves_four_point hu _ (quadric_point_mem B (-Q))
  rw [show g • _ = _ from quadric_local_translate W i c x t ht] at hp
  refine quadric_projective_descent _ u (moves_four_nonzero hu (quadric_point_nonzero B _)) hp (fun σ => ?_)
  have hσ := moves_four_map σ.toRingHom hu
  rw [show liftGroup σ.toRingHom g = g * _ from quadric_local_twist W i c x t ht σ] at hσ
  exact quadric_moved_eq hσ (moves_four_mul hu (quadric_restriction_moves W i c Q hQ σ))

theorem quadric_global_models [NumberField K] (hP : StableLineInput K 4)
    (c : TorsionCocycle W 4)
    (h : (∀ v : FinitePrime K, LocalKummerCondition W (finitePlaceEmbedding v) c) ∧
      (∀ v : InfinitePlace K, LocalKummerCondition W (infinitePlaceEmbedding v) c)) :
    ∃ (x : Fin 20 → K) (t : GroupFour (AlgebraicClosure K)),
      Transporter (actualTranslationFour W) c x t ∧
      (∀ v : FinitePrime K, HigherLocalModels.solubleFour (WeilPairAdmissible.model x v)) ∧
      (∀ v : InfinitePlace K, HigherLocalModels.solubleFour (embed x v)) := by
  obtain ⟨x,t,ht⟩ := quadric_global_transporter W hP c h
  refine ⟨x,t,ht,fun v => quadric_local_soluble W _ c (h.1 v) x t ht,fun v => ?_⟩
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact quadric_local_soluble W _ c (h.2 v) x t ht

end SelmerRank.HigherSiegel
