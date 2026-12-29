import SelmerRank.PfaffianIntegralChart
import SelmerRank.PfaffianChartLinear

/-! The linear operator of the actual double-pivot chart and its evaluation
on dual numbers at the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3600
noncomputable section
open Matrix TrivSqZeroExt
open scoped Classical MatrixGroups

namespace SelmerRank.PfaffianWeilOperator
open QuadricIntegralChart (clear clear_map)
open PfaffianIntegralGroup PfaffianIntegralChart PfaffianWeilTangent

variable {R S : Type} [CommRing R] [CommRing S]

def den (t : Fin 48 → R) := (B t).det ^ 2 * (A t).det

def left (s : R) (t : Fin 48 → R) : Mat R :=
  diagonal (fun i => if i = 0 then s else 1) * A t

def act (s : R) (t : Fin 48 → R) (a : Fin 50 → R) :=
  pfaffianActionMatrix (left s t) (B t) *ᵥ a

theorem den_map (f : R →+* S) (t : Fin 48 → R) : f (den t) = den (f ∘ t) := by
  rw [den,den,map_mul,map_pow,RingHom.map_det,RingHom.map_det]
  exact congrArg₂ (· * ·) (congrArg (fun M => Matrix.det M ^ 2) (B_map f t))
    (congrArg Matrix.det (A_map f t))

theorem left_map (f : R →+* S) (s : R) (t : Fin 48 → R) :
    (left s t).map f = left (f s) (f ∘ t) := by
  simp [left,Matrix.map_mul,A_map,apply_ite f]

theorem act_map (f : R →+* S) (s : R) (t : Fin 48 → R) (a : Fin 50 → R) :
    f ∘ act s t a = act (f s) (f ∘ t) (f ∘ a) := by
  unfold act
  funext i
  rw [Function.comp_apply,f.map_mulVec,pfaffianActionMatrix_map,left_map,B_map]

theorem den_zero : den (0:Fin 48 → R) = 1 := by simp [den,A_zero,B_zero]

variable {F : Type} [Field F]

def chartAction (t : Fin 48 → F) (a : Fin 50 → F) := act (den t)⁻¹ t a

theorem chartAction_zero (a : Fin 50 → F) : chartAction 0 a = a := by
  simp [chartAction,den_zero,act,left,A_zero,B_zero,pfaffianActionMatrix_one_field]

theorem chartAction_eq (t : Fin 48 → F) (h : Valid t) (a : Fin 50 → F) :
    chartAction t a = pfaffianVectorTransform a (correct (pair t h)).val.2.val
      (correct (pair t h)).val.1.val := by
  rw [chartAction,act,pfaffianActionMatrix_field]
  have he : ((character (pair t h))⁻¹ : Fˣ).val = (den t)⁻¹ := by
    rw [Units.val_inv_eq_inv_val]
    rfl
  change _ = pfaffianVectorTransform a ((PfaffianIntegralGroup.diag _).val * A t) (1 * B t)
  rw [one_mul,diag_val,he]
  rfl

local notation "D" => TrivSqZeroExt R R

def infinitesimal (t : Fin 48 → R) : Fin 48 → D := fun i => inr (t i)

theorem infinitesimal_eq (t : Fin 48 → R) :
    infinitesimal t = (inr (1:R) : D) • ((inlHom R R) ∘ t) := by
  funext i
  apply TrivSqZeroExt.ext <;>
    simp [infinitesimal,TrivSqZeroExt.snd_mul,MulOpposite.smul_eq_mul_unop]

theorem tangent_smul (s : R) (t : Fin 48 → R) : tangent (s • t) = s • tangent t := by
  simp only [tangent,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem clear_smul {n : ℕ} [NeZero n] (s : R) (X : Matrix (Fin n) (Fin n) R) :
    clear (s • X) = s • clear X := by
  simp [clear,smul_sub,Matrix.smul_single]

theorem A_dual (t : Fin 48 → R) : A (infinitesimal t) = dualMatrix 1 (clear (tangent t).1) := by
  rw [A,infinitesimal_eq,tangent_smul,Prod.smul_fst,clear_smul,← (tangent_map (inlHom R R) t).1,
    ← clear_map,dualMatrix_perturb]

theorem B_dual (t : Fin 48 → R) : B (infinitesimal t) = dualMatrix 1 (clear (tangent t).2) := by
  rw [B,infinitesimal_eq,tangent_smul,Prod.smul_snd,clear_smul,← (tangent_map (inlHom R R) t).2,
    ← clear_map,dualMatrix_perturb]

theorem den_dual (t : Fin 48 → R) :
    (den (infinitesimal t)).snd = -(tangent t).1 0 0 + 2 * -(tangent t).2 0 0 := by
  rw [den,A_dual,B_dual,tangent_character (clear (tangent t).1, clear (tangent t).2)]
  simp [dχ,clear,trace_sub,(tangent_trace t).1,(tangent_trace t).2]

theorem left_dual (t : Fin 48 → R) :
    left (1 - inr (den (infinitesimal t)).snd) (infinitesimal t) =
    dualMatrix 1 (slice (tangent t)).1 := by
  rw [left,den_dual,A_dual]
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul]
  have hm : mark (tangent t) = (tangent t).2 0 0 := rfl
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul]
    split <;> simp [dualMatrix]
  · rw [TrivSqZeroExt.snd_mul]
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [slice_apply,hm,pivot,dualMatrix,clear]
        ring
      · simp [slice_apply,hm,pivot,dualMatrix,clear,Ne.symm hj]
    · simp [slice_apply,hm,pivot,dualMatrix,clear,hi,Ne.symm hi]

theorem right_dual (t : Fin 48 → R) : B (infinitesimal t) = dualMatrix 1 (slice (tangent t)).2 := by
  rw [B_dual]
  have he : clear (tangent t).2 = (slice (tangent t)).2 := by
    simp [slice_apply,clear,pivot,Matrix.smul_single]
    rfl
  rw [he]

theorem vec_slice (a : Fin 50 → F) (t : Fin 48 → F) :
    vec a (slice (tangent t)) = quotientTangent a *ᵥ t := by
  unfold tangent
  simp only [map_sum,map_smul]
  rw [PfaffianWeilTangent.vec_sum]
  funext i
  simp [Matrix.mulVec,dotProduct,quotientTangent,mul_comm]

theorem dual_action (a b : Fin 50 → F) (z : PfaffianWeilTangent.Pair F) (i : Fin 50) :
    ((pfaffianActionMatrix (dualMatrix 1 z.1) (dualMatrix 1 z.2) *ᵥ dualVector a b) i).snd =
      vec a z i + b i := by
  let C := pfaffianActionMatrix (dualMatrix 1 z.1) (dualMatrix 1 z.2)
  have h₀ : C.map (fstHom F F F).toRingHom = 1 := by
    unfold C
    rw [pfaffianActionMatrix_map]
    exact pfaffianActionMatrix_one_field
  have h₁ : ((C *ᵥ (fun j => inl (a j))) i).snd = vec a z i := by
    have ha : pfaffianCoordinateMatrices (fun k => inlHom F F (a k)) =
        fun k => dualMatrix (pfaffianCoordinateMatrices a k) 0 := by
      funext k
      rw [pfaffianCoordinateMatrices_map]
      rfl
    unfold C
    change ((pfaffianActionMatrix (dualMatrix 1 z.1) (dualMatrix 1 z.2) *ᵥ
      (fun k => inlHom F F (a k))) i).snd = _
    rw [pfaffianActionMatrix_mulVec]
    simp only [ha]
    exact matrixSpan_dual _ _ _ _ _ _
  have h₂ : ((C *ᵥ (fun j => inr (b j))) i).snd = b i := by
    rw [Matrix.mulVec,dotProduct,snd_sum]
    have hc (j : Fin 50) : (C i j).fst=(1 : Matrix (Fin 50) (Fin 50) F) i j :=
      congrFun (congrFun h₀ i) j
    simp only [snd_mul,fst_inr,snd_inr,hc,MulOpposite.op_zero,zero_smul,add_zero,smul_eq_mul]
    exact congrFun (one_mulVec b) i
  rw [show dualVector a b = (fun j => inl (a j)) + (fun j => inr (b j)) from
    funext (fun j => (inl_fst_add_inr_snd_eq (dualVector a b j)).symm),
    Matrix.mulVec_add,Pi.add_apply,snd_add]
  exact congrArg₂ (· + ·) h₁ h₂

theorem act_dual (t : Fin 48 → F) (a b : Fin 50 → F) (i : Fin 50) :
    (act (1 - inr (den (infinitesimal t)).snd) (infinitesimal t) (dualVector a b) i).snd =
      (quotientTangent a *ᵥ t + b) i := by
  rw [act,left_dual,right_dual,dual_action,vec_slice]
  rfl

end SelmerRank.PfaffianWeilOperator
