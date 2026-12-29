import SelmerRank.HigherWindowIntegral
import SelmerRank.HigherClearing
import SelmerRank.HigherClearingLinear

/-! Rational translates of a finite adelic lattice. Clearing the
coefficients after the rational change of variables costs one fixed
scalar per translate, independent of the window height. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
open Matrix NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open WeilPairAdmissible WeilPairAction HigherWeilRepresentation
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  {N : Type} [Group N] [MulAction N (Fin d → K)]

omit [∀ v, TopologicalSpace (G v)] in
theorem cleared_translate [NeZero d] (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (D : CuspData) (P : (Fin d → K) → Prop) (δ : Arch G)
    (g : N) (hm : ∀ x, embed (g • x) = action L δ⁻¹ (embed x))
    (A : Matrix (Fin d) (Fin d) K) (hA : ∀ x, A *ᵥ x = g • x)
    (hP : ∀ x, P x → Good D (g • x))
    (ha : ∃ a : K, a ≠ 0 ∧ ∀ x, P x → Cleared a x) :
    ClearedTranslate L D P δ := by
  obtain ⟨a,ha,h⟩ := ha
  obtain ⟨b,hb,hb'⟩ := clear_linear A
  refine ⟨fun x => g • x,fun x y he => ?_,hm,b*a,mul_ne_zero hb ha,fun x hx =>
    ⟨hP x hx,?_⟩⟩
  · exact (smul_left_cancel g he)
  · have h₁ : IntegralPoint (a • x) := h x hx
    have h₂ := hb' _ h₁
    rw [Matrix.mulVec_smul,hA,←mul_smul] at h₂
    exact h₂

local instance chArch (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

attribute [local instance] QuadricAdelicAction.action PfaffianAdelicAction.action

theorem arch_four (g : QuadricWeilGroup.GroupFour K) (x : Fin 20 → K) :
    embed (g • x) = action actFour (WeilBeta.arch (QuadricWeilAdeles.δGroup K) g) (embed x) := by
  funext v
  rw [action,actFour,four_act]
  exact QuadricAdelicAction.smul_map (algebraMap K v.Completion) g x

theorem arch_five (g : PfaffianWeilGroup.GroupFive K) (x : Fin 50 → K) :
    embed (g • x) = action actFive (WeilBeta.arch (PfaffianWeilAdeles.δGroup K) g) (embed x) := by
  funext v
  rw [action,actFive,five_act]
  exact PfaffianAdelicAction.smul_map (algebraMap K v.Completion) g x

def pointsFour (q : QuadricWeilBeta.Class K) (P : (Fin 20 → K) → Prop) (x : Fin 20 → K) :=
  P x ∧ integral (@SMul.smul _ _ (QuadricAdelicAction.adelicAction K).toSMul
    (QuadricWeilBeta.beta q) (model x))

theorem translateFour (q : QuadricWeilBeta.Class K) (P : (Fin 20 → K) → Prop)
    (g : QuadricWeilGroup.GroupFour K) (hg : ∀ x, P x → Good cuspData4 (g⁻¹ • x)) :
    ClearedTranslate actFour cuspData4 (pointsFour q P) (WeilBeta.arch (QuadricWeilAdeles.δGroup K) g) := by
  refine cleared_translate _ _ _ _ g⁻¹ (fun x => ?_) (matrix (four K) g⁻¹)
    (fun x => ?_) (fun x hx => hg x hx.1) ?_
  · rw [arch_four,map_inv]
  · exact matrix_act (four K) quadricActionMatrix (fun s t y => quadricActionMatrix_field y s t) g⁻¹ x
  · obtain ⟨a,ha,h⟩ := beta_four q
    exact ⟨a,ha,fun x hx => h x hx.2⟩

def pointsFive (q : PfaffianWeilBeta.Class K) (P : (Fin 50 → K) → Prop) (x : Fin 50 → K) :=
  P x ∧ integral (@SMul.smul _ _ (PfaffianAdelicAction.adelicAction K).toSMul
    (PfaffianWeilBeta.beta q) (model x))

theorem translateFive (q : PfaffianWeilBeta.Class K) (P : (Fin 50 → K) → Prop)
    (g : PfaffianWeilGroup.GroupFive K) (hg : ∀ x, P x → Good cuspData5 (g⁻¹ • x)) :
    ClearedTranslate actFive cuspData5 (pointsFive q P) (WeilBeta.arch (PfaffianWeilAdeles.δGroup K) g) := by
  refine cleared_translate _ _ _ _ g⁻¹ (fun x => ?_) (matrix (five K) g⁻¹)
    (fun x => ?_) (fun x hx => hg x hx.1) ?_
  · rw [arch_five,map_inv]
  · exact matrix_act (five K) pfaffianActionMatrix (fun s t y => pfaffianActionMatrix_field y s t) g⁻¹ x
  · obtain ⟨a,ha,h⟩ := beta_five q
    exact ⟨a,ha,fun x hx => h x hx.2⟩

end SelmerRank.HigherSiegel
