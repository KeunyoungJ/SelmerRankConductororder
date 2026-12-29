import SelmerRank.HigherKramerLocal
import SelmerRank.HigherRootModel
import SelmerRank.HigherHilbertIndex

/-! An arbitrary local short equation has an integral primitive
representative under scaling, including at the wild places. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "π" => finiteUnitsMap v (globalUniformizer v)

theorem kramer_primitive_step (p : A × A) (h : ¬ localPrimitive v p) :
    ∃ q : A × A, (⟨π,0,0,0⟩ : VariableChange F) • localEquation v p = localEquation v q := by
  have hw : w π⁻¹.val = WithZero.exp 1 := by
    simpa using hilbert_uniformizer_value v (-1)
  have hi (a : A) (n : ℕ) (ha : a ∈ localResidueIdeal v n) :
      ∃ b : A, (b:F) = π⁻¹.val^n * (a:F) := by
    apply (adicCompletionIntegers.integers K v).exists_of_le_one
    change w (π⁻¹.val^n * (a:F)) ≤ 1
    rw [map_mul,map_pow,hw]
    refine (mul_le_mul' le_rfl (mem_localResidueIdeal v n a |>.mp ha)).trans ?_
    rw [residueThreshold,←WithZero.exp_nsmul,←WithZero.exp_add,nsmul_eq_mul,mul_one,add_neg_cancel,WithZero.exp_zero]
  rw [localPrimitive,not_or,not_not,not_not] at h
  obtain ⟨x,hx⟩ := hi _ 4 h.1
  obtain ⟨y,hy⟩ := hi _ 6 h.2
  refine ⟨(x,y),?_⟩
  ext1
  · simp [localEquation,variableChange_a₁]
  · simp [localEquation,variableChange_a₂]
  · simp [localEquation,variableChange_a₃]
  · rw [variableChange_a₄]
    simpa [localEquation] using hx.symm
  · rw [variableChange_a₆]
    simpa [localEquation] using hy.symm

theorem kramer_primitive_model (x y : F) (hd : (localShort x y).Δ ≠ 0) :
    ∃ u : Fˣ, ∃ p : A × A, localPrimitive v p ∧
      (⟨u,0,0,0⟩ : VariableChange F) • localShort x y = localEquation v p := by
  let W := localShort x y
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let P := fun n : ℕ => ∃ u : Fˣ, ∃ p : A × A,
    (⟨u,0,0,0⟩ : VariableChange F) • W = localEquation v p ∧
      w (localEquation v p).Δ = residueThreshold n
  have hi (u : Fˣ) (p : A × A) (hp : (⟨u,0,0,0⟩ : VariableChange F) • W = localEquation v p) :
      w (localEquation v p).Δ = residueThreshold (localNatOrder v (localDiscriminant v p)) := by
    rw [localEquation_disc,localNatOrder_val]
    intro h
    have he := congrArg WeierstrassCurve.Δ hp
    rw [variableChange_Δ,localEquation_disc,h] at he
    exact mul_ne_zero (pow_ne_zero _ u⁻¹.ne_zero) hd he
  have hP : ∃ n, P n := by
    obtain ⟨u,p,hp⟩ := local_short_model v W
    exact ⟨_,u,p,hp,hi u p hp⟩
  obtain ⟨u,p,hp,he⟩ := Nat.find_spec hP
  refine ⟨u,p,?_,hp⟩
  by_contra hn
  obtain ⟨q,hq⟩ := kramer_primitive_step v p hn
  have hu : (⟨π*u,0,0,0⟩ : VariableChange F) • W = localEquation v q := by
    rw [show (⟨π*u,0,0,0⟩ : VariableChange F) =
      (⟨π,0,0,0⟩ : VariableChange F) * (⟨u,0,0,0⟩ : VariableChange F) by rw [VariableChange.mul_def]; simp,
      mul_smul,hp,hq]
  have hL := Nat.find_min' hP (show P _ from ⟨_,_,hu,hi _ _ hu⟩)
  have h₁ := hi _ _ hu
  rw [←hq,variableChange_Δ,map_mul,map_pow,he,show w π⁻¹.val = WithZero.exp 1 by
      simpa using hilbert_uniformizer_value v (-1),residueThreshold,residueThreshold,
    ←WithZero.exp_nsmul,←WithZero.exp_add,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at h₁
  omega

end SelmerRank.HigherRecord

