import SelmerRank.CubicWindowDefinable
import SelmerRank.QuarticShellWindowBounds

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank.CubicPoint
open CubicSiegel QuarticPoint
variable {K : Type} [Field K] [NumberField K]

def cubicShellScale (K : Type) [Field K] [NumberField K] (Z : ℝ) :=
  Z^(1/(12*(Module.finrank ℚ K:ℝ)))

def cubicShellSection (p : ArchPair K) (s : ℝ) : ArchSpace K := fun v =>
  let c := quarticArchReal v s
  TernaryCubic.ofCoordinates (fun i => c * cubicWeierstrassCoordinates
    (archCompletionOfMixed v p.1 / c^4) (archCompletionOfMixed v p.2 / c^6) i)

def cubicShellCoords (p : ArchPair K) (s : ℝ) (v : InfinitePlace K) (i : Fin 10) : ℂ :=
  s * cubicWeierstrassCoordinates (archMixedLinear v p.1 / (s:ℂ)^4)
    (archMixedLinear v p.2 / (s:ℂ)^6) i

theorem cubicShellCoords_eq (p : ArchPair K) (s : ℝ) :
    cubicShellCoords p s = cubicArchCoeffs (cubicShellSection p s) := by
  funext v i
  rw [cubicArchCoeffs,cubicShellSection,TernaryCubic.coordinates_ofCoordinates]
  have he : Completion.extensionEmbedding v (quarticArchReal v s) = (s:ℂ) := by
    unfold quarticArchReal
    split
    · rename_i hv
      rw [←Completion.extensionEmbeddingOfIsReal_apply hv]
      exact congrArg Complex.ofReal ((Completion.ringEquivRealOfIsReal hv).apply_symm_apply _)
    · rename_i hv
      exact (Completion.ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hv)).apply_symm_apply _
  simp only [map_mul,cubicShellCoords,he]
  congr 1
  fin_cases i <;> simp [cubicWeierstrassCoordinates,he,archCompletionOfMixed_apply]

def cubicShellAction (M : CubicArchMatrix K) (y : Fin 10 → mixedSpace K)
    (v : InfinitePlace K) (i : Fin 10) : ℂ :=
  ∑ j, M v i j * archMixedLinear v (y j)

omit [NumberField K] in
theorem cubicShellAction_eq (g : CubicArchGroup K) (y : Fin 10 → mixedSpace K) :
    cubicShellAction (cubicArchMatrix g) y = cubicArchCoeffs (archAct g (cubicMixedArch y)) := by
  funext v i
  rw [cubicArchMatrix_apply]
  simp only [cubicShellAction,cubicMixedArch_coeffs]

abbrev CubicShellParams (K P : Type) [Field K] := (ℝ × ℝ) × ℝ × CubicArchMatrix K × P
abbrev CubicShellWitness (K D : Type) [Field K] [NumberField K] := (ArchPair K × CubicWindowWitness K) × D

variable {P D : Type} (Ω : (P × ArchPair K) × D → Prop) (d : ℝ)

def cubicShellWindowGraph (z : (CubicShellParams K P × (Fin 10 → mixedSpace K)) × CubicShellWitness K D) : Prop :=
  let u := z.1.1
  let p := z.2.1.1
  archDomain p ∧ u.1.1 ≤ archPairHeight p ∧ archPairHeight p < u.1.2 ∧
    Ω ((u.2.2.2,p),z.2.2) ∧ cubicWindowGraph d (cubicShellCoords p u.2.1)
      (cubicShellAction u.2.2.1 z.1.2) z.2.1.2

def cubicShellParams (a : IntegralContent K) (Z : ℝ) (g : CubicArchGroup K) (t : P) :
    CubicShellParams K P :=
  (((excessNorm a)^12*Z,(excessNorm a)^12*(2*Z)),cubicShellScale K Z,cubicArchMatrix g⁻¹,t)

def cubicShellWindow (a : IntegralContent K) (Z : ℝ) (g : CubicArchGroup K) (t : P) :
    Set (Fin 10 → mixedSpace K) :=
  {y | ∃ p, quarticShellSlice a Z p ∧ (∃ z, Ω ((t,p),z)) ∧
    ∃ w ∈ cubicSmallWindow K d,
      cubicMixedArch y = archAct g (archAct w (cubicShellSection p (cubicShellScale K Z)))}

theorem cubicShellWindow_eq (a : IntegralContent K) (Z : ℝ) (g : CubicArchGroup K) (t : P) :
    cubicShellWindow Ω d a Z g t =
      {y | ∃ w, cubicShellWindowGraph Ω d ((cubicShellParams a Z g t,y),w)} := by
  ext y
  simp only [cubicShellWindow,Set.mem_ofPred_eq,cubicShellWindowGraph,cubicShellParams,
    cubicShellCoords_eq,cubicShellAction_eq,quarticShellSlice]
  constructor
  · rintro ⟨p,hp,⟨z,hz⟩,w,hw,he⟩
    have h : archAct g⁻¹ (cubicMixedArch y) = archAct w (cubicShellSection p (cubicShellScale K Z)) := by
      rw [he,←archAct_mul,inv_mul_cancel]
      exact one_smul (CubicArchGroup K) _
    obtain ⟨u,hu⟩ := (cubicWindowGraph_iff _ _ _).mpr ⟨w,hw,h⟩
    exact ⟨((p,u),z),hp.1,hp.2.1,hp.2.2,hz,hu⟩
  · rintro ⟨⟨⟨p,u⟩,z⟩,hp,h₁,h₂,hz,hu⟩
    obtain ⟨w,hw,he⟩ := (cubicWindowGraph_iff _ _ _).mp ⟨u,hu⟩
    refine ⟨p,⟨hp,h₁,h₂⟩,⟨z,hz⟩,w,hw,?_⟩
    rw [←he,←archAct_mul,mul_inv_cancel]
    exact (one_smul (CubicArchGroup K) _).symm

end SelmerRank.CubicPoint
