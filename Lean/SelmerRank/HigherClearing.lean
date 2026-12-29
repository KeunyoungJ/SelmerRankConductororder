import SelmerRank.CubicDenominators
import SelmerRank.QuadricAdelicAction
import SelmerRank.PfaffianAdelicAction
import SelmerRank.HigherWeilRepresentation

/-! One clearing scalar for each fixed finite-adelic group element.
All rational points integral after the given finite action are covered. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
open NumberField Filter Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open WeilPairAdmissible WeilPairAction HigherWeilRepresentation
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

def Cleared (a : K) (x : Fin d → K) : Prop :=
  ∀ i, a * x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K)

theorem clear_matrix [NeZero d] (A : ∀ v : FinitePrime K, Matrix (Fin d) (Fin d) (LocalField v))
    (hA : ∀ᶠ v in cofinite, A v = 1) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : Fin d → K, ∀ y : Models K d, integral y →
      (∀ v, model x v = A v *ᵥ y v) → Cleared a x := by
  obtain ⟨b,hb,h⟩ := CubicSiegel.finitePlace_common_denominator
    (fun v (ij : Fin d × Fin d) => A v ij.1 ij.2) (by
      filter_upwards [hA] with v hv
      intro ij
      rw [hv,one_apply]
      split <;> simp)
  refine ⟨b,fun he => hb (RingOfIntegers.coe_injective he),fun x y hy hx i => ?_⟩
  obtain ⟨c,hc⟩ := (integral_iff_finitePrimes_unitBall ((b:K) * x i)).mpr (by
    intro v
    rw [map_mul,show algebraMap K (LocalField v) (x i) = (A v *ᵥ y v) i from congrFun (hx v) i]
    rw [mulVec,dotProduct,Finset.mul_sum]
    apply (localValuation v).map_sum_le
    intro j _
    rw [← mul_assoc,map_mul]
    exact (mul_le_of_le_one_right zero_le (hy v j)).trans (h v (i,j)))
  exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨c,by simp,hc⟩

theorem clear_action [NeZero d] {G : FinitePrime K → Type} [∀ v, Group (G v)]
    [∀ v, MulAction (G v) (Fin d → LocalField v)]
    (L : ∀ v, G v → Matrix (Fin d) (Fin d) (LocalField v))
    (hL : ∀ v g x, L v g *ᵥ x = g • x) (b : ∀ v, G v)
    (hb : ∀ᶠ v in cofinite, b v = 1) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : Fin d → K, integral (fun v => b v • model x v) → Cleared a x := by
  obtain ⟨a,ha,h⟩ := clear_matrix (fun v => L v (b v)⁻¹) (by
    filter_upwards [hb] with v hv
    rw [hv,inv_one]
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [hL,one_smul,one_mulVec])
  exact ⟨a,ha,fun x hx => h x _ hx (fun v => by rw [hL,inv_smul_smul])⟩

local instance chFinite (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

attribute [local instance] QuadricAdelicAction.action PfaffianAdelicAction.action

theorem clear_four (b : QuadricWeilAdeles.GroupF K) (hb : ∀ᶠ v in cofinite, b v = 1) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : Fin 20 → K,
      integral (@SMul.smul _ _ (QuadricAdelicAction.adelicAction K).toSMul b (model x)) → Cleared a x := by
  apply clear_action (G:=fun v => QuadricWeilGroup.GroupFour (LocalField v))
    (fun v => matrix (four (LocalField v))) _ (fun v => b v) hb
  exact fun v g x => four_act (F:=LocalField v) g x

theorem clear_five (b : PfaffianWeilAdeles.GroupF K) (hb : ∀ᶠ v in cofinite, b v = 1) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : Fin 50 → K,
      integral (@SMul.smul _ _ (PfaffianAdelicAction.adelicAction K).toSMul b (model x)) → Cleared a x := by
  apply clear_action (G:=fun v => PfaffianWeilGroup.GroupFive (LocalField v))
    (fun v => matrix (five (LocalField v))) _ (fun v => b v) hb
  exact fun v g x => five_act (F:=LocalField v) g x

theorem beta_four (q : QuadricWeilBeta.Class K) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : Fin 20 → K,
      integral (@SMul.smul _ _ (QuadricAdelicAction.adelicAction K).toSMul
        (QuadricWeilBeta.beta q) (model x)) → Cleared a x :=
  clear_four _ (QuadricWeilBeta.beta_cofinite.mono fun _ h => h q)

theorem beta_five (q : PfaffianWeilBeta.Class K) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : Fin 50 → K,
      integral (@SMul.smul _ _ (PfaffianAdelicAction.adelicAction K).toSMul
        (PfaffianWeilBeta.beta q) (model x)) → Cleared a x :=
  clear_five _ (PfaffianWeilBeta.beta_cofinite.mono fun _ h => h q)

end SelmerRank.HigherSiegel
