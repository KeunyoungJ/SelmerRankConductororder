import SelmerRank.QuarticProjectiveAction
import SelmerRank.Selmer
import SelmerRank.QuarticBadRecord
import Mathlib.Algebra.Group.Action.Pi

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical NumberField MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

local instance archCompletion_charZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

abbrev QuarticArchGroup (K : Type) [Field K] [NumberField K] :=
  ∀ v : InfinitePlace K, (PGL(Fin 2,v.Completion))ᵐᵒᵖ

abbrev QuarticArchSpace (K : Type) [Field K] [NumberField K] :=
  ∀ v : InfinitePlace K, BinaryQuartic v.Completion

instance quarticArchMulAction : MulAction (QuarticArchGroup K) (QuarticArchSpace K) :=
  Pi.mulAction'

def quarticArchMap : (GL (Fin 2) K)ᵐᵒᵖ →* QuarticArchGroup K where
  toFun g v := op (ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap K v.Completion) g.unop))
  map_one' := by funext v; simp
  map_mul' g h := by funext v; simp

def quarticArchArithmeticGroup (K : Type) [Field K] [NumberField K] :
    Subgroup (QuarticArchGroup K) :=
  (globalQuarticIntegralSubgroup K).map quarticArchMap

def quarticArchEmbedding (f : BinaryQuartic K) : QuarticArchSpace K :=
  fun v=>f.map (algebraMap K v.Completion)

theorem quarticArchEmbedding_injective : Function.Injective (quarticArchEmbedding (K:=K)) := by
  intro f h he
  let v : InfinitePlace K := Classical.choice inferInstance
  exact BinaryQuartic.map_injective _ (congrFun he v)

theorem quarticArchMap_smul (g : (GL (Fin 2) K)ᵐᵒᵖ) (f : BinaryQuartic K) :
    quarticArchEmbedding (g • f)=quarticArchMap g • quarticArchEmbedding f := by
  funext v
  change (f.transform g.unop.val).map (algebraMap K v.Completion)=
    op (ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap K v.Completion) g.unop)) •
      (f.map (algebraMap K v.Completion))
  rw [quarticProjective_smul_mk,BinaryQuartic.map_transform]
  rfl

theorem quarticArchArithmetic_orbit_iff (f h : BinaryQuartic K) :
    quarticArchEmbedding h ∈ MulAction.orbit (quarticArchArithmeticGroup K) (quarticArchEmbedding f) ↔
      h∈MulAction.orbit (globalQuarticIntegralSubgroup K) f := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨u,hu,he⟩ := g.property
    refine ⟨⟨u,hu⟩,quarticArchEmbedding_injective ?_⟩
    change quarticArchEmbedding (u • f)=quarticArchEmbedding h
    rw [quarticArchMap_smul,he]
    exact hg
  · rintro ⟨g,hg⟩
    refine ⟨⟨quarticArchMap g.val,⟨g.val,g.property,rfl⟩⟩,?_⟩
    change quarticArchMap g.val • quarticArchEmbedding f=quarticArchEmbedding h
    rw [←quarticArchMap_smul]
    exact congrArg quarticArchEmbedding hg

/-- The stabilizer of an everywhere nonsingular archimedean tuple is
bounded by a constant depending only on the number field. -/
theorem quarticArchStabilizer_bound (r : QuarticArchSpace K)
    (hr : ∀ v,(r v).nonsingular) :
    Finite (MulAction.stabilizer (QuarticArchGroup K) r) ∧
      Nat.card (MulAction.stabilizer (QuarticArchGroup K) r)≤
        24^(Fintype.card (InfinitePlace K)) := by
  let S := MulAction.stabilizer (QuarticArchGroup K) r
  let T (v : InfinitePlace K) :=
    MulAction.stabilizer (PGL(Fin 2,v.Completion))ᵐᵒᵖ (r v)
  have h (v : InfinitePlace K) := quarticProjectiveStabilizer_bound (r v) (hr v)
  let (v : InfinitePlace K) : Fintype (T v) := @Fintype.ofFinite _ (h v).1
  let f (s : S) (v : InfinitePlace K) : T v := ⟨s.val v,congrFun s.property v⟩
  have hi : Function.Injective f := by
    intro s s' he
    apply Subtype.ext
    funext v
    exact congrArg Subtype.val (congrFun he v)
  refine ⟨Finite.of_injective f hi,?_⟩
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_pi] at hc
  exact hc.trans (by
    calc
      _ ≤ ∏ _v : InfinitePlace K, (24:ℕ) := Finset.prod_le_prod fun v _=>(h v).2
      _ = _ := by simp)

theorem quarticArchEmbedding_nonsingular (f : BinaryQuartic K) (hf : f.nonsingular) :
    ∀ v,(quarticArchEmbedding f v).nonsingular :=
  fun _v=>(BinaryQuartic.map_nonsingular _ _).mpr hf


omit [NumberField K] in
theorem integralQuartic_injective :
    Function.Injective (integralQuartic (K:=K)) := by
  intro x y he
  funext i
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  have h := congrArg BinaryQuartic.coeffs he
  have h' := congrFun h i
  change (BinaryQuartic.ofCoeffs _).coeffs i=(BinaryQuartic.ofCoeffs _).coeffs i at h'
  rw [BinaryQuartic.coeffs_ofCoeffs,BinaryQuartic.coeffs_ofCoeffs] at h'
  exact h'

theorem quarticArchArithmetic_countable : Countable (quarticArchArithmeticGroup K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable (Matrix (Fin 2) (Fin 2) K) := by change Countable (Fin 2→Fin 2→K); infer_instance
  let : Countable (GL (Fin 2) K) := Units.val_injective.countable
  let : Countable ((GL (Fin 2) K)ᵐᵒᵖ) := (MulOpposite.unop_injective).countable
  let f : globalQuarticIntegralSubgroup K → quarticArchArithmeticGroup K := fun g=>
    ⟨quarticArchMap g.val,⟨g.val,g.property,rfl⟩⟩
  apply Function.Surjective.countable (f:=f)
  rintro ⟨g,hg⟩
  obtain ⟨u,hu,he⟩ := hg
  exact ⟨⟨u,hu⟩,Subtype.ext he⟩

end SelmerRank
