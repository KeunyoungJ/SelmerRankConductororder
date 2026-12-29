import SelmerRank.QuarticArchStandardWindow

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option Elab.async false
noncomputable section
open Matrix Set
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def quarticArchChartBox (S : Set (Fin 2→F)) : Set (QuarticChartAxis→F) :=
  {x | x ∘ Sum.inl∈quarticArchStandardWindow F ∧ x ∘ Sum.inr∈S}

omit [CharZero F] in
theorem quarticArchChartBox_den (S : Set (Fin 2→F)) (x : QuarticChartAxis→F)
    (hx : x∈quarticArchChartBox S) : quarticChartDen x≠0 :=
  quarticArchStandardWindow_den (x ∘ Sum.inl) hx.1

omit [CharZero F] in
theorem quarticArchChartBox_compact [ProperSpace F] (S : Set (Fin 2→F)) (hS : IsCompact S) :
    IsCompact (quarticArchChartBox S) :=
  (Homeomorph.sumPiEquivProdPi (Fin 3) (Fin 2) (fun _=>F)).isCompact_preimage.mpr
    (quarticArchStandardWindow_compact.prod hS)

theorem quarticArchChartBox_injOn (h2 : ‖(2:F)‖=2)
    (m : QuarticChartFamily F) (G H : Matrix (Fin 2) (Fin 2) F)
    (hG : G.det≠0) (hH : H.det≠0) (S : Set (Fin 2→F))
    (hp : InjOn m.parameters S) (hns : ∀ s∈S,(m.model (QuarticChartFamily.center s)).nonsingular) :
    InjOn (m.chart G H) (quarticArchChartBox S) := by
  intro x hx y hy h
  have hxden := quarticArchChartBox_den S x hx
  have hyden := quarticArchChartBox_den S y hy
  have hs : x ∘ Sum.inr=y ∘ Sum.inr := hp hx.2 hy.2 (by
    rw [←m.invariants x G H hG hH hxden,←m.invariants y G H hG hH hyden,h])
  let f := (m.model x).transform G
  have hf : f.nonsingular := by
    apply ((m.model x).normalized_transform G hG).2.2.mpr
    rw [←m.model_center x]
    exact hns _ hx.2
  have hm : m.model y=m.model x := by rw [←m.model_center y,←hs,m.model_center]
  have ht := congrArg (fun z : QuarticChartAxis→F=>
    BinaryQuartic.ofCoeffs (z ∘ quarticChartAugmentIndex.symm)) h
  simp only [QuarticChartFamily.chart,quarticFullChartApply,hm,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id,BinaryQuartic.ofCoeffs_coeffs] at ht
  change f.transform (quarticChartGroupPart x*H)=f.transform (quarticChartGroupPart y*H) at ht
  have ht' := congrArg (fun z : BinaryQuartic F=>z.transform H⁻¹) ht
  have hcancel (g : Matrix (Fin 2) (Fin 2) F) :
      (f.transform (g*H)).transform H⁻¹=f.transform g := by
    rw [BinaryQuartic.transform_mul f (g*H) H⁻¹,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH),Matrix.mul_one]
  rw [hcancel (quarticChartGroupPart x),hcancel (quarticChartGroupPart y)] at ht'
  have hq : x ∘ Sum.inl=y ∘ Sum.inl :=
    quarticArchStandardWindow_action_injOn h2 f hf hx.1 hy.1 ht'
  funext i
  cases i with
  | inl i => exact congrFun hq i
  | inr i => exact congrFun hs i

end SelmerRank
