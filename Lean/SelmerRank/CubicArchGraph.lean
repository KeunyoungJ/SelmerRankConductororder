import SelmerRank.CubicBodyBounds
import SelmerRank.QuarticShellWindow

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
namespace RealExpComplex
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem sum {ι : Type} (s : Finset ι) (f : ι → E → ℂ) (h : ∀ i ∈ s, RealExpComplex E (f i)) :
    RealExpComplex E (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (E:=E) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem eval {ι : Type} (p : MvPolynomial ι ℂ) (x : E → ι → ℂ)
    (hx : ∀ i, RealExpComplex E (fun z => x z i)) :
    RealExpComplex E (fun z => MvPolynomial.eval (x z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using const (E:=E) a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (hx i)

theorem cubicAction (M : E → Matrix (Fin 3) (Fin 3) ℂ)
    (hM : ∀ i j, RealExpComplex E (fun z => M z i j)) (i j : Fin 10) :
    RealExpComplex E (fun z => cubicActionMatrix (M z) i j) := by
  let X : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℂ) := fun i j => MvPolynomial.X (i,j)
  let x := fun z (a : Fin 3 × Fin 3) => M z a.1 a.2
  have he (z : E) : MvPolynomial.eval (x z) (cubicActionMatrix X i j) = cubicActionMatrix (M z) i j := by
    have hm : X.map (MvPolynomial.eval (x z)) = M z := by
      ext k l
      exact MvPolynomial.eval_X _
    exact congrFun (congrFun ((cubicActionMatrix_map (MvPolynomial.eval (x z)) X).trans
      (congrArg cubicActionMatrix hm)) i) j
  simp_rw [←he]
  exact eval _ x (fun a => hM a.1 a.2)

theorem detThree (M : E → Matrix (Fin 3) (Fin 3) ℂ)
    (hM : ∀ i j, RealExpComplex E (fun z => M z i j)) :
    RealExpComplex E (fun z => (M z).det) := by
  simp_rw [Matrix.det_fin_three]
  repeat' first
    | exact hM _ _
    | apply RealExpComplex.sub
    | apply RealExpComplex.add
    | apply RealExpComplex.mul

theorem sectionCoeff (A B : E → ℂ) (hA : RealExpComplex E A) (hB : RealExpComplex E B) (i : Fin 10) :
    RealExpComplex E (fun z => cubicWeierstrassCoordinates (A z) (B z) i) := by
  fin_cases i <;> first | exact hA | exact hB | exact const _

end RealExpComplex

namespace CubicPoint
variable {K : Type} [Field K] [NumberField K]
open CubicSiegel QuarticPoint

abbrev CubicArchMatrix (K : Type) [Field K] := InfinitePlace K → Fin 10 → Fin 10 → ℂ
abbrev CubicWindowMatrix (K : Type) [Field K] := InfinitePlace K → Matrix (Fin 3) (Fin 3) ℂ

def cubicArchMatrix (g : CubicArchGroup K) : CubicArchMatrix K :=
  fun v i j => Completion.extensionEmbedding v (basisImage g v j i)

def cubicArchCoeffs (r : ArchSpace K) (v : InfinitePlace K) (i : Fin 10) : ℂ :=
  Completion.extensionEmbedding v ((r v).coordinates i)

omit [NumberField K] in
theorem cubicArchMatrix_apply (g : CubicArchGroup K) (r : ArchSpace K) (v : InfinitePlace K) (i : Fin 10) :
    cubicArchCoeffs (archAct g r) v i = ∑ j, cubicArchMatrix g v i j * cubicArchCoeffs r v j := by
  rw [cubicArchCoeffs,archAct,act_expansion,map_sum]
  simp only [map_mul,cubicArchMatrix,basisImage,cubicArchCoeffs]

omit [NumberField K] in
theorem cubicMixedArch_coeffs (y : Fin 10 → mixedSpace K) (v : InfinitePlace K) (i : Fin 10) :
    cubicArchCoeffs (cubicMixedArch y) v i = archMixedLinear v (y i) := by
  rw [cubicArchCoeffs,cubicMixedArch,TernaryCubic.coordinates_ofCoordinates,archCompletionOfMixed_apply]

omit [NumberField K] in
theorem cubicArchCoeffs_injective : Function.Injective (cubicArchCoeffs (K:=K)) := by
  intro f h he
  funext v
  apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
  funext i
  exact (Completion.extensionEmbedding v).injective (congrFun (congrFun he v) i)

end CubicPoint
end SelmerRank
