import SelmerRank.QuarticChartAnalytic
import SelmerRank.MatrixSLChartDerivative

/-! Functions paired with their first-order dual numbers form a subring.
Applying a ring-polynomial formula in this subring propagates strict
derivatives. A reciprocal is permitted when the base value is nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open TrivSqZeroExt
open scoped Classical

namespace SelmerRank.HigherWeilJet
variable {F : Type} [NontriviallyNormedField F]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
local notation "D" => TrivSqZeroExt F F

def RingAt (F : Type) [NontriviallyNormedField F] {V : Type} [NormedAddCommGroup V]
    [NormedSpace F V] (x : V) : Subring ((V → F) × (V → TrivSqZeroExt F F)) where
  carrier := {p | (∀ u, (p.2 u).fst = p.1 x) ∧ QuarticJet x p.1 (fun u => (p.2 u).snd)}
  zero_mem' := ⟨fun _ => rfl,QuarticJet.const x 0⟩
  one_mem' := ⟨fun _ => rfl,QuarticJet.const x 1⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨fun u => ?_,hp.2.add hq.2⟩
    change (p.2 u + q.2 u).fst = p.1 x + q.1 x
    rw [fst_add,hp.1,hq.1]
  neg_mem' := by
    intro p hp
    refine ⟨fun u => ?_,hp.2.neg⟩
    change (-(p.2 u)).fst = -p.1 x
    rw [fst_neg,hp.1]
  mul_mem' := by
    intro p q hp hq
    refine ⟨fun u => ?_,(hp.2.mul hq.2).congr (fun u => ?_)⟩
    · change (p.2 u * q.2 u).fst = p.1 x * q.1 x
      rw [fst_mul,hp.1,hq.1]
    · change _ = (p.2 u * q.2 u).snd
      rw [snd_mul,hp.1,hq.1,smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,
        mul_comm (p.2 u).snd]

variable {x : E}

def value (y : E) : RingAt F x →+* F where
  toFun a := a.val.1 y
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def dual (u : E) : RingAt F x →+* D where
  toFun a := a.val.2 u
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem dual_fst (a : RingAt F x) (u : E) : (dual u a).fst = value x a :=
  a.property.1 u

theorem jet (a : RingAt F x) :
    QuarticJet x (fun y => value y a) (fun u => (dual u a).snd) := a.property.2

def constant (x : E) : F →+* RingAt F x where
  toFun a := ⟨(fun _ => a,fun _ => inl a),fun _ => rfl,QuarticJet.const x a⟩
  map_zero' := Subtype.ext (Prod.ext rfl (funext fun _ => map_zero (inlHom F F)))
  map_one' := Subtype.ext (Prod.ext rfl (funext fun _ => map_one (inlHom F F)))
  map_add' a b := Subtype.ext (Prod.ext rfl (funext fun _ => map_add (inlHom F F) a b))
  map_mul' a b := Subtype.ext (Prod.ext rfl (funext fun _ => map_mul (inlHom F F) a b))

def reciprocal (a : RingAt F x) (h : value x a ≠ 0) : RingAt F x :=
  ⟨(fun y => (value y a)⁻¹,fun u => ⟨(value x a)⁻¹, -(value x a ^ 2)⁻¹ * (dual u a).snd⟩),
    fun _ => rfl,(jet a).inv h⟩

theorem value_reciprocal (a : RingAt F x) (h : value x a ≠ 0) (y : E) :
    value y (reciprocal a h) = (value y a)⁻¹ := rfl

theorem dual_reciprocal_one (a : RingAt F x) (h : value x a = 1) (u : E) :
    dual u (reciprocal a (h.trans_ne one_ne_zero)) = (1 : D) - inr (dual u a).snd := by
  change (⟨(value x a)⁻¹, -(value x a ^ 2)⁻¹ * (dual u a).snd⟩ : D) = _
  rw [h]
  apply TrivSqZeroExt.ext <;> simp

def coordinate {ι : Type} [Fintype ι] (x : ι → F) (i : ι) : RingAt F x :=
  ⟨(fun y => y i,fun u => ⟨x i,u i⟩),fun _ => rfl,QuarticJet.coord x i⟩

theorem derivative {ι : Type} [Fintype ι] (a : ι → RingAt F x) :
    ∃ L : E →L[F] (ι → F), HasStrictFDerivAt (fun y i => value y (a i)) L x ∧
      ∀ u i, L u i = (dual u (a i)).snd := by
  choose L hL he using fun i => jet (a i)
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL,fun u i => he i u⟩

end SelmerRank.HigherWeilJet
