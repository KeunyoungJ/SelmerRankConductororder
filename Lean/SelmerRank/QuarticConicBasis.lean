import SelmerRank.QuarticFiniteProjectiveCocycle
import SelmerRank.TraceZeroAdjoint

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K] (p : Pair K)
local notation "W" => shortCurve p
local notation "Kbar" => AlgebraicClosure K

def finiteAdjointAction (c : TorsionCocycle W 2) [IsGalois K (↥(cocycleField c))] :
    SemilinearGaloisAction (K:=K) (L:=↥(cocycleField c)) (V:=Fin 3→↥(cocycleField c)) where
  act σ x := adjoint3 (finiteCocycle p c σ) (fun j=>σ (x j))
  one x := by rw [finiteCocycle_one,adjoint3_one]; rfl
  mul σ τ x := by
    rw [finiteCocycle_mul,adjoint3_mul]
    congr 1
    exact (adjoint3_map σ.toRingHom (finiteCocycle p c τ) (fun j=>τ (x j))).symm
  add σ x y := by
    simp only [Pi.add_apply,map_add]
    exact adjoint3_add _ _ _
  smul σ a x := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact adjoint3_smul _ _ _

/-- A basis over the algebraic closure of the twisted ternary
space, obtained over the finite field of the torsion cocycle. -/
structure ConicBasis (c : TorsionCocycle W 2) where
  B : Matrix (Fin 3) (Fin 3) Kbar
  nonsing : B.det≠0
  fixed : ∀ j σ, adjoint3 (projectiveCocycle p c σ) (fun i=>σ (B i j))=(fun i=>B i j)

theorem conicBasis_nonempty (c : TorsionCocycle W 2) : Nonempty (ConicBasis p c) := by
  let : Finite (GeometricTorsion W 2) := finiteTorsion p
  obtain ⟨hfin,hG⟩ := cocycleField_finite_galois c
  let E := cocycleField c
  let : FiniteDimensional K E := hfin
  let : IsGalois K E := hG
  obtain ⟨B,hB,hfix⟩ := (finiteAdjointAction p c).exists_fixed_basis
  let B' := B.map (algebraMap E Kbar)
  refine ⟨⟨B',?_,?_⟩⟩
  · intro hz
    have he := (algebraMap E Kbar).map_det B
    change (algebraMap E Kbar) B.det = B'.det at he
    rw [hz] at he
    exact hB ((map_eq_zero_iff _ (algebraMap E Kbar).injective).mp he)
  · intro j σ
    let τ := AlgEquiv.restrictNormalHom E σ
    have he := congrArg (fun x : Fin 3→E => fun i=>(algebraMap E Kbar) (x i)) (hfix j τ)
    change (fun i => algebraMap E Kbar
      (adjoint3 (finiteCocycle p c τ) (fun i=>τ (B i j)) i)) = (fun i=>B' i j) at he
    rw [adjoint3_map,finiteCocycle_spec] at he
    exact (by congr 1; funext i; exact (AlgEquiv.restrictNormalHom_apply E σ (B i j)).symm :
      adjoint3 (projectiveCocycle p c σ) (fun i=>σ (B' i j)) = _).trans he

end SelmerRank.QuarticDescent
