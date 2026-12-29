import SelmerRank.QuarticIntegralImage

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem matrixGL_open_entries_det {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (A B : Set R) (hA : IsOpen A) (hB : IsOpen B) :
    IsOpen {g : GL (Fin 2) R | (∀ i j,g.val i j∈A) ∧ g.val.det∈B} := by
  have hc : Continuous (fun g : GL (Fin 2) R=>g.val) := Units.continuous_val
  have he (i j : Fin 2) : Continuous (fun g : GL (Fin 2) R=>g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  have hentry (i j : Fin 2) : IsOpen {g : GL (Fin 2) R | g.val i j∈A} :=
    hA.preimage (he i j)
  have hh : IsOpen {g : GL (Fin 2) R | ∀ i j,g.val i j∈A} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i=>isOpen_iInter_of_finite (hentry i))
  have hdet : IsOpen {g : GL (Fin 2) R | g.val.det∈B} :=
    hB.preimage (hc.matrix_det)
  exact hh.inter hdet

theorem valuation_one_isOpen {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [Valued F Γ] : IsOpen {x : F | (Valued.v : Valuation F Γ) x=1} := by
  simpa only [Valuation.restrict_eq_one_iff] using
    (Valued.isOpen_sphere F (r:=1) one_ne_zero)

theorem localGL2_isOpen :
    IsOpen {g : GL (Fin 2) (LocalField v) | localGL2 v g.val} := by
  let A : Set (LocalField v) := LocalIntegers v
  let B : Set (LocalField v) := {x | localValuation v x=1}
  have hA : IsOpen A := Valued.isOpen_valuationSubring (LocalField v)
  have hB : IsOpen B := valuation_one_isOpen
  exact matrixGL_open_entries_det A B hA hB

theorem localQuarticU_isOpen : IsOpen (localQuarticU v : Set (LocalQuarticPGL v)) := by
  rw [←localQuarticU_image]
  exact (MulOpposite.opHomeomorph.isOpenMap.comp projectiveGL_mk_isOpenMap) _ (localGL2_isOpen v)

end SelmerRank
