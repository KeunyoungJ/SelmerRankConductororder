import SelmerRank.HigherArchTransfer

/-! Stability of the actual integral beta lattices and exact transfer of
their rational orbits and stabilizers to the archimedean subgroups. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 36000
set_option maxRecDepth 4800
set_option Elab.async false
noncomputable section
open NumberField Set MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open HigherBetaOrbit
variable {K : Type} [Field K] [NumberField K]

section Four
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilBeta

attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

variable (q : QuadricWeilBeta.Class K)

def stabilizerFour (x : Fin 20 → K) :
    stabilizer (rationalFour q) x ≃* stabilizer (gammaFour q) (embed x) :=
  stabEquiv (rationalFour q) _ arch_injective embed embed_injective embed_smulFour x

theorem stabilizerFour_card (x : Fin 20 → K) :
    Nat.card (stabilizer (gammaFour q) (embed x)) = Nat.card (stabilizer (rationalFour q) x) :=
  (Nat.card_congr (stabilizerFour q x).toEquiv).symm

def orbitFour (x : Fin 20 → K) : MulAction.orbit (rationalFour q) x ≃ MulAction.orbit (gammaFour q) (embed x) :=
  orbitEquiv (rationalFour q) _ arch_injective embed embed_injective embed_smulFour x

theorem orbitFour_apply (x : Fin 20 → K) (y : MulAction.orbit (rationalFour q) x) :
    (orbitFour q x y).val = embed y.val := rfl

def integralOrbitFour (x : Fin 20 → K) :
    (Σ o : IntegralOrbitQuotient (rationalFour q) x (integralFour q),
      MulAction.orbit (rationalFour q) o.out.val) ≃
        IntegralOrbitPoint (G:=GroupFour K) x (integralFour q) :=
  orbitPoints (rationalFour q) x (integralFour q) (fun g y => (integralFour_smul q g y).mpr)

theorem integralOrbitFour_apply (x : Fin 20 → K)
    (o : IntegralOrbitQuotient (rationalFour q) x (integralFour q))
    (y : MulAction.orbit (rationalFour q) o.out.val) :
    (integralOrbitFour q x ⟨o,y⟩).val = y.val := rfl

end Four

section Five
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilBeta

attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

variable (q : PfaffianWeilBeta.Class K)

def stabilizerFive (x : Fin 50 → K) :
    stabilizer (rationalFive q) x ≃* stabilizer (gammaFive q) (embed x) :=
  stabEquiv (rationalFive q) _ arch_injective embed embed_injective embed_smulFive x

theorem stabilizerFive_card (x : Fin 50 → K) :
    Nat.card (stabilizer (gammaFive q) (embed x)) = Nat.card (stabilizer (rationalFive q) x) :=
  (Nat.card_congr (stabilizerFive q x).toEquiv).symm

def orbitFive (x : Fin 50 → K) : MulAction.orbit (rationalFive q) x ≃ MulAction.orbit (gammaFive q) (embed x) :=
  orbitEquiv (rationalFive q) _ arch_injective embed embed_injective embed_smulFive x

theorem orbitFive_apply (x : Fin 50 → K) (y : MulAction.orbit (rationalFive q) x) :
    (orbitFive q x y).val = embed y.val := rfl

def integralOrbitFive (x : Fin 50 → K) :
    (Σ o : IntegralOrbitQuotient (rationalFive q) x (integralFive q),
      MulAction.orbit (rationalFive q) o.out.val) ≃
        IntegralOrbitPoint (G:=GroupFive K) x (integralFive q) :=
  orbitPoints (rationalFive q) x (integralFive q) (fun g y => (integralFive_smul q g y).mpr)

theorem integralOrbitFive_apply (x : Fin 50 → K)
    (o : IntegralOrbitQuotient (rationalFive q) x (integralFive q))
    (y : MulAction.orbit (rationalFive q) o.out.val) :
    (integralOrbitFive q x ⟨o,y⟩).val = y.val := rfl

end Five

end SelmerRank.HigherSiegel
