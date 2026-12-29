import SelmerRank.HigherWindowRational
import SelmerRank.HigherBetaOrbit

/-! Stability of the actual integral beta lattices and exact transfer of
their rational orbits and stabilizers to the archimedean subgroups. -/
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 36000
set_option maxRecDepth 4800
set_option Elab.async false
noncomputable section
open NumberField Set MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open HigherBetaOrbit HigherWeilRepresentation WeilPairAdmissible
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem embed_injective : Function.Injective (embed (K:=K) (d:=d)) := by
  intro x y he
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact funext fun i => (algebraMap K v.Completion).injective (congrFun (congrFun he v) i)

local instance chOrbit (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilBeta

@[instance_reducible] def archActionFour (K : Type) [Field K] [NumberField K] :
    MulAction (QuadricWeilBeta.Arch K) (Vectors K 20) where
  smul g x v := (WeilPairAction.four v.Completion).act (g v) (x v)
  one_smul x := funext fun v => (WeilPairAction.four v.Completion).act_one (x v)
  mul_smul g h x := funext fun v => (WeilPairAction.four v.Completion).act_mul (g v) (h v) (x v)

attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

theorem archActionFour_smul (g : QuadricWeilBeta.Arch K) (x : Vectors K 20) :
    g • x = action actFour g x := by
  funext v
  exact (four_act (g v) (x v)).symm

theorem embed_smulFour (g : GroupFour K) (x : Fin 20 → K) :
    embed (g • x) = WeilBeta.arch (δGroup K) g • embed x := by
  rw [archActionFour_smul,arch_four]

variable (q : QuadricWeilBeta.Class K)

abbrev rationalFour := betaSubgroup (QuadricAdelicAction.phi K) (quotientU K) (beta q)
abbrev gammaFour := gamma (beta q)

def groupFour : rationalFour q ≃* gammaFour q :=
  groupEquiv (rationalFour q) (WeilBeta.arch (δGroup K)) arch_injective

theorem groupFour_apply (g : rationalFour q) :
    (groupFour q g).val = WeilBeta.arch (δGroup K) g.val := rfl

theorem embed_betaFour (g : rationalFour q) (x : Fin 20 → K) :
    embed (g • x) = groupFour q g • embed x := embed_smulFour g.val x

abbrev integralFour (x : Fin 20 → K) := integral (beta q • model x)

theorem integralFour_smul (g : rationalFour q) (x : Fin 20 → K) :
    integralFour q (g • x) ↔ integralFour q x :=
  integral_iff _ _ _ model integral QuadricAdelicAction.model_smul QuadricAdelicAction.integral_smul g x

theorem pointsFour_smul (P : (Fin 20 → K) → Prop)
    (hP : ∀ g : GroupFour K, ∀ x, P x → P (g • x))
    (g : rationalFour q) (x : Fin 20 → K) : pointsFour q P (g • x) ↔ pointsFour q P x :=
  and_congr (stable_iff P hP g.val x) (integralFour_smul q g x)

theorem pointsFour_arch (P : (Fin 20 → K) → Prop)
    (hP : ∀ g : GroupFour K, ∀ x, P x → P (g • x)) (g : gammaFour q) :
    MapsTo (fun y => g • y) (embed '' {x | pointsFour q P x}) (embed '' {x | pointsFour q P x}) :=
  image_stable (rationalFour q) (WeilBeta.arch (δGroup K)) embed embed_smulFour (pointsFour q P)
    (fun a x => (pointsFour_smul q P hP a x).mpr) g

end Four

section Five
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilBeta

@[instance_reducible] def archActionFive (K : Type) [Field K] [NumberField K] :
    MulAction (PfaffianWeilBeta.Arch K) (Vectors K 50) where
  smul g x v := (WeilPairAction.five v.Completion).act (g v) (x v)
  one_smul x := funext fun v => (WeilPairAction.five v.Completion).act_one (x v)
  mul_smul g h x := funext fun v => (WeilPairAction.five v.Completion).act_mul (g v) (h v) (x v)

attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

theorem archActionFive_smul (g : PfaffianWeilBeta.Arch K) (x : Vectors K 50) :
    g • x = action actFive g x := by
  funext v
  exact (five_act (g v) (x v)).symm

theorem embed_smulFive (g : GroupFive K) (x : Fin 50 → K) :
    embed (g • x) = WeilBeta.arch (δGroup K) g • embed x := by
  rw [archActionFive_smul,arch_five]

variable (q : PfaffianWeilBeta.Class K)

abbrev rationalFive := betaSubgroup (PfaffianAdelicAction.phi K) (quotientU K) (beta q)
abbrev gammaFive := gamma (beta q)

def groupFive : rationalFive q ≃* gammaFive q :=
  groupEquiv (rationalFive q) (WeilBeta.arch (δGroup K)) arch_injective

theorem groupFive_apply (g : rationalFive q) :
    (groupFive q g).val = WeilBeta.arch (δGroup K) g.val := rfl

theorem embed_betaFive (g : rationalFive q) (x : Fin 50 → K) :
    embed (g • x) = groupFive q g • embed x := embed_smulFive g.val x

abbrev integralFive (x : Fin 50 → K) := integral (beta q • model x)

theorem integralFive_smul (g : rationalFive q) (x : Fin 50 → K) :
    integralFive q (g • x) ↔ integralFive q x :=
  integral_iff _ _ _ model integral PfaffianAdelicAction.model_smul PfaffianAdelicAction.integral_smul g x

theorem pointsFive_smul (P : (Fin 50 → K) → Prop)
    (hP : ∀ g : GroupFive K, ∀ x, P x → P (g • x))
    (g : rationalFive q) (x : Fin 50 → K) : pointsFive q P (g • x) ↔ pointsFive q P x :=
  and_congr (stable_iff P hP g.val x) (integralFive_smul q g x)

theorem pointsFive_arch (P : (Fin 50 → K) → Prop)
    (hP : ∀ g : GroupFive K, ∀ x, P x → P (g • x)) (g : gammaFive q) :
    MapsTo (fun y => g • y) (embed '' {x | pointsFive q P x}) (embed '' {x | pointsFive q P x}) :=
  image_stable (rationalFive q) (WeilBeta.arch (δGroup K)) embed embed_smulFive (pointsFive q P)
    (fun a x => (pointsFive_smul q P hP a x).mpr) g

end Five

end SelmerRank.HigherSiegel
