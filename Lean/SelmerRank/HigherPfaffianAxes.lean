import SelmerRank.PfaffianDifferential
import SelmerRank.PfaffianDiscriminant

/-! Select coordinates adapted to a three-dimensional kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Matrix Module
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

theorem pfaffian_kernel_axes (U : Submodule F (Fin 5 → F)) (hU : 3 ≤ finrank F U)
    (t : Fin 5 → F) (ht : t ≠ 0) (h : t ∈ U) :
    ∃ G : Matrix (Fin 5) (Fin 5) F, G.det ≠ 0 ∧ G.col 2 = t ∧
      ∀ i : Fin 5, 2 ≤ i → G.col i ∈ U := by
  let a : U := ⟨t,h⟩
  obtain ⟨b,hb⟩ := exists_linearIndependent_pair_of_one_lt_finrank (show 1 < finrank F U by omega)
    (show a ≠ 0 from fun he => ht (congrArg Subtype.val he))
  obtain ⟨c,hc⟩ := exists_linearIndependent_snoc_of_lt_finrank hb (show 2 < finrank F U by omega)
  have hh := hc.map' U.subtype (Submodule.ker_subtype U)
  obtain ⟨d,hd⟩ := exists_linearIndependent_cons_of_lt_finrank hh (show 3 < finrank F (Fin 5 → F) by simp)
  obtain ⟨e,he⟩ := exists_linearIndependent_cons_of_lt_finrank hd (show 4 < finrank F (Fin 5 → F) by simp)
  let v : Fin 5 → Fin 5 → F := Fin.cons e (Fin.cons d (U.subtype ∘ Fin.snoc ![a,b] c))
  let G : Matrix (Fin 5) (Fin 5) F := Matrix.of fun i j => v j i
  have hG : LinearIndependent F G.col := he
  refine ⟨G,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hG)),rfl,fun i hi => ?_⟩
  fin_cases i
  · contradiction
  · contradiction
  · exact h
  · exact b.property
  · exact c.property

theorem pfaffian_differential_self (A : AlternatingFive F) (t : Fin 5 → F) (ht : pfaffianCurvePoint A t) :
    pfaffianDifferential A t t = 0 := by
  rw [pfaffianDifferential_apply]
  rcases ht with ⟨h₁,h₂,h₃,h₄,h₅⟩
  simp only [pfaffianFour] at h₁ h₂ h₃ h₄ h₅
  funext i
  fin_cases i <;> simp [pfaffianFourDifferential]
  · linear_combination 2*h₁
  · linear_combination 2*h₂
  · linear_combination 2*h₃
  · linear_combination 2*h₄
  · linear_combination 2*h₅


theorem pfaffian_differential_entry (x : Fin 50 → F) (i j : Fin 5) :
    pfaffianDerivativeCoefficient x i j 2 =
      (-1)^i.val * pfaffianDifferential (pfaffianCoordinateModel x)
        (Pi.single 2 1) (Pi.single j 1) i.rev := by
  rw [pfaffianDifferential_apply,pfaffianEvaluation_single,pfaffianEvaluation_single]
  fin_cases i <;> simp [pfaffianCoordinateModel,pfaffianDerivativeCoefficient,pfaffianOrderedCoefficient,
    pfaffianFourDifferential,Fin.succAbove] <;> ring

theorem pfaffian_column_obstruction (x : Fin 50 → F)
    (h : pfaffianCurvePoint (pfaffianCoordinateModel x) (Pi.single 2 1))
    (hd : ∀ j : Fin 5, 2 ≤ j →
      pfaffianDifferential (pfaffianCoordinateModel x) (Pi.single 2 1) (Pi.single j 1) = 0) :
    pfaffianDiscriminant x = 0 := by
  apply det_eq_zero_of_column_eq_zero (9:Fin 15)
  intro i
  rw [pfaffianDiscriminantMatrix]
  split
  · rename_i hi
    let b : Fin 5 := ⟨i.val,hi⟩
    change orderedQuadraticCoeff (pfaffianOrderedCoefficient x b) 9 = 0
    rw [orderedQuadraticCoeff,show pfaffianQuadraticMonomial 9=(2,2) from rfl]
    simp only [ite_true,add_zero]
    rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
    simp only [pfaffianEvaluation_single,pfaffianCoordinateModel,pfaffianFour] at h₁ h₂ h₃ h₄ h₅
    clear_value b
    fin_cases b <;> simp [pfaffianOrderedCoefficient,Fin.succAbove,h₁,h₂,h₃,h₄,h₅]
  · let b : Fin 10 := ⟨i.val-5,by omega⟩
    change orderedQuadraticCoeff (pfaffianOmegaOrderedCoefficient x b) 9 = 0
    rw [orderedQuadraticCoeff,show pfaffianQuadraticMonomial 9=(2,2) from rfl]
    simp only [ite_true,add_zero,pfaffianOmegaOrderedCoefficient]
    have hw : 2 ≤ (pfaffianOmegaComplement b).2.2.1 := by clear_value b; fin_cases b <;> decide
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [pfaffian_differential_entry x k,hd _ hw,Pi.zero_apply,mul_zero,mul_zero]


theorem pfaffian_tangent_basis (x : Fin 50 → F) (t : Fin 5 → F) (ht : t ≠ 0)
    (hp : pfaffianCurvePoint (pfaffianCoordinateModel x) t)
    (hr : finrank F (LinearMap.range (pfaffianDifferential (pfaffianCoordinateModel x) t)) < 3) :
    ∃ G : Matrix (Fin 5) (Fin 5) F, G.det ≠ 0 ∧ G.col 2 = t ∧
      ∀ i : Fin 5, 2 ≤ i → pfaffianDifferential (pfaffianCoordinateModel x) t (G.col i) = 0 := by
  let L := pfaffianDifferential (pfaffianCoordinateModel x) t
  have hd := L.finrank_range_add_finrank_ker
  have hV : finrank F (PfaffianCoordinates F)=5 := by simp [PfaffianCoordinates]
  rw [hV] at hd
  change finrank F (LinearMap.range L) < 3 at hr
  have hU : 3 ≤ finrank F (LinearMap.ker L) := by omega
  obtain ⟨G,hG,he,h⟩ := pfaffian_kernel_axes (LinearMap.ker L) hU t ht
    (LinearMap.mem_ker.mpr (pfaffian_differential_self _ _ hp))
  exact ⟨G,hG,he,fun i hi => LinearMap.mem_ker.mp (h i hi)⟩

end SelmerRank.HigherSiegel
