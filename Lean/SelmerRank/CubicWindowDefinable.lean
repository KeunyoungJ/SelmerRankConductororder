import SelmerRank.CubicWindowGraph

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank.CubicPoint
open CubicSiegel QuarticPoint
variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem cubicWindowBox_definable (d : ℝ) (M : E → Mat3 ℂ)
    (h : ∀ i j, RealExpComplex E (fun z => M z i j)) :
    RealExpRegion E (fun z => cubicWindowBox d (M z)) :=
  ((h 2 2).eq (.const 1)).and (RealExpRegion.all _ fun i => RealExpRegion.all _ fun j =>
    RealExpRegion.le ((h i j).sub (.const _)).norm (.const d))

theorem cubicWindowProduct_definable (M N : E → Mat3 ℂ)
    (hm : ∀ i j, RealExpComplex E (fun z => M z i j))
    (hn : ∀ i j, RealExpComplex E (fun z => N z i j)) :
    RealExpRegion E (fun z => M z * N z = (M z * N z) 2 2 • (1 : Mat3 ℂ)) := by
  have h (i j : Fin 3) : RealExpComplex E (fun z => (M z * N z) i j) :=
    RealExpComplex.sum _ _ (fun k _ => (hm i k).mul (hn k j))
  rw [show (fun z => M z * N z = (M z * N z) 2 2 • (1 : Mat3 ℂ)) =
    (fun z => ∀ i j, (M z * N z) i j = (M z * N z) 2 2 * (1 : Mat3 ℂ) i j) from
      funext fun _ => propext ⟨fun he i j => congrFun (congrFun he i) j,Matrix.ext⟩]
  exact RealExpRegion.all _ fun i => RealExpRegion.all _ fun j =>
    (h i j).eq ((h 2 2).mul (.const _))

theorem cubicWindowGraph_definable (d : ℝ) (r f : E → InfinitePlace K → Fin 10 → ℂ)
    (w : E → CubicWindowWitness K)
    (hr : ∀ v i, RealExpComplex E (fun z => r z v i))
    (hf : ∀ v i, RealExpComplex E (fun z => f z v i))
    (hm : ∀ v i j, RealExpComplex E (fun z => (w z).1 v i j))
    (hn : ∀ v i j, RealExpComplex E (fun z => (w z).2 v i j)) :
    RealExpRegion E (fun z => cubicWindowGraph d (r z) (f z) (w z)) := by
  unfold cubicWindowGraph
  apply RealExpRegion.all
  intro v
  dsimp only
  let M := fun z => (w z).1 v
  let N := fun z => (w z).2 v
  have hM := RealExpComplex.detThree M (hm v)
  have hN := RealExpComplex.detThree N (hn v)
  refine RealExpRegion.and ?_ ((hM.eq (.const 0)).not.and ((hN.eq (.const 0)).not.and
    (RealExpRegion.and ?_ ?_)))
  · exact (cubicWindowBox_definable d M (hm v)).and ((cubicWindowBox_definable d N (hn v)).and
      ((cubicWindowProduct_definable M N (hm v) (hn v)).and
        (cubicWindowProduct_definable N M (hn v) (hm v))))
  · by_cases hv : v.IsReal
    · simp only [hv,true_implies]
      exact RealExpRegion.all _ fun i => RealExpRegion.all _ fun j =>
        (RealExpRegion.eq (hm v i j).2 (.const 0)).and (RealExpRegion.eq (hn v i j).2 (.const 0))
    · simp only [hv,false_implies]
      exact RealExpRegion.truth
  · exact RealExpRegion.all _ fun i => (hM.mul (hf v i)).eq
      (RealExpComplex.sum _ _ (fun j _ => (RealExpComplex.cubicAction M (hm v) i j).mul (hr v j)))

end SelmerRank.CubicPoint
