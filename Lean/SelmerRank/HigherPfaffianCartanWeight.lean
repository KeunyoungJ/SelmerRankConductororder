import SelmerRank.HigherFisherTrace
import SelmerRank.PfaffianTorusWeights
import SelmerRank.TraceFreeCartanDifferences
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Integral torus weights determine the valuation of the diagonal
factors in any ordered value group by projection onto coordinates
of the finitely generated subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel

variable {Γ : Type} [AddCommGroup Γ]

def traceWeight (p q : Fin 5 → Γ) (i : Fin 50) :=
  let a := pfaffianTorusIndex i
  p a.1 + q a.2.1 + q a.2.2

theorem trace_weight_sum_int (p q : Fin 5 → ℤ) (h : (∑ i,p i) + 2 * (∑ i,q i) = 0)
    (m : Fin 50 →₀ ℕ) (hm : m ∈ pfaffianDiscriminantPolynomial.support) :
    ∑ i ∈ m.support, m i • traceWeight p q i = 0 := by
  have he := pfaffianTorusWeightZero pfaffian_relative.diagonal m hm (pfaffianCartanDifferences p q)
  simp_rw [pfaffianCartan_weight p q h] at he
  simp only [nsmul_eq_mul,traceWeight]
  apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
  rw [Finset.mul_sum,mul_zero]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  ring

theorem trace_weight_kernel_int (p q : Fin 5 → ℤ) (h : (∑ i,p i) + 2 * (∑ i,q i) = 0)
    (m : Fin 50 →₀ ℕ) (hm : m ∈ pfaffianDiscriminantPolynomial.support)
    (hw : ∀ i ∈ m.support, traceWeight p q i = 0) :
    (∀ i, p i = p 0) ∧ (∀ i, q i = q 0) := by
  have he : pfaffianCartanDifferences p q = 0 := by
    apply monomialWeightMatrix_kernel pfaffianDiscriminantPolynomial pfaffianIntegerWeight
      (pfaffianTorusDiscriminantStability PfaffianTorus.finite) m hm
    funext i
    change torusWeightValue _ _ i.val = 0
    rw [pfaffianCartan_weight p q h]
    exact (congrArg (5 * ·) (hw i.val i.property)).trans (mul_zero _)
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact sub_eq_zero.mp (congrFun he (.inl i))
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact sub_eq_zero.mp (congrFun he (.inr i))


theorem trace_weight_sum_free [Module.Free ℤ Γ] (p q : Fin 5 → Γ)
    (h : (∑ i,p i) + 2 • (∑ i,q i) = 0)
    (m : Fin 50 →₀ ℕ) (hm : m ∈ pfaffianDiscriminantPolynomial.support) :
    ∑ i ∈ m.support, m i • traceWeight p q i = 0 := by
  let b := Module.Free.chooseBasis ℤ Γ
  apply b.ext_elem_iff.mpr
  intro i
  let f := b.coord i
  have hs : (∑ k, f (p k)) + 2 * (∑ k, f (q k)) = 0 := by
    have hv := congrArg f h
    simpa [map_sum,nsmul_eq_mul] using hv
  have hw := trace_weight_sum_int (f ∘ p) (f ∘ q) hs m hm
  change f _ = f _
  simp only [map_sum,map_nsmul,map_zero,traceWeight,map_add]
  exact hw

theorem trace_weight_kernel_free [Module.Free ℤ Γ] (p q : Fin 5 → Γ)
    (h : (∑ i,p i) + 2 • (∑ i,q i) = 0)
    (m : Fin 50 →₀ ℕ) (hm : m ∈ pfaffianDiscriminantPolynomial.support)
    (hw : ∀ i ∈ m.support, traceWeight p q i = 0) :
    (∀ i, p i = p 0) ∧ (∀ i, q i = q 0) := by
  let b := Module.Free.chooseBasis ℤ Γ
  have he (i : Module.Free.ChooseBasisIndex ℤ Γ) :
      (∀ k, b.coord i (p k) = b.coord i (p 0)) ∧ (∀ k, b.coord i (q k) = b.coord i (q 0)) := by
    let f := b.coord i
    have hs : (∑ k, f (p k)) + 2 * (∑ k, f (q k)) = 0 := by
      have hv := congrArg f h
      simpa [map_sum,nsmul_eq_mul] using hv
    apply trace_weight_kernel_int (f ∘ p) (f ∘ q) hs m hm
    intro k hk
    simpa [traceWeight] using congrArg f (hw k hk)
  exact ⟨fun k => b.ext_elem_iff.mpr fun i => (he i).1 k,fun k => b.ext_elem_iff.mpr fun i => (he i).2 k⟩


theorem trace_weight_group [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (p q : Fin 5 → Γ) (h : (∑ i,p i) + 2 • (∑ i,q i) = 0)
    (m : Fin 50 →₀ ℕ) (hm : m ∈ pfaffianDiscriminantPolynomial.support)
    (hw : ∀ i ∈ m.support, 0 ≤ traceWeight p q i) :
    (∀ i, p i = p 0) ∧ (∀ i, q i = q 0) := by
  let S := Submodule.span ℤ (Set.range p ∪ Set.range q)
  let : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ ((Set.finite_range p).union (Set.finite_range q))
  let a := fun i => (⟨p i,Submodule.subset_span (Or.inl ⟨i,rfl⟩)⟩ : S)
  let b := fun i => (⟨q i,Submodule.subset_span (Or.inr ⟨i,rfl⟩)⟩ : S)
  have ha : (∑ i,a i) + 2 • (∑ i,b i) = 0 := by
    apply Subtype.ext
    change S.subtype ((∑ i,a i) + 2 • (∑ i,b i)) = S.subtype 0
    rw [map_add,map_sum,map_nsmul,map_sum,map_zero]
    exact h
  have he := congrArg S.subtype (trace_weight_sum_free a b ha m hm)
  rw [map_sum,map_zero] at he
  simp only [map_nsmul,map_add,traceWeight] at he
  have he' : ∑ i ∈ m.support, m i • traceWeight p q i = 0 := he
  have hw' : ∀ i ∈ m.support, traceWeight a b i = 0 := by
    intro i hi
    apply Subtype.ext
    change traceWeight p q i = 0
    have hn := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => nsmul_nonneg (hw j hj) (m j))).mp he' i hi
    by_contra hne
    exact (nsmul_pos (lt_of_le_of_ne (hw i hi) (Ne.symm hne))
      (Finsupp.mem_support_iff.mp hi)).ne' hn
  obtain ⟨hp,hq⟩ := trace_weight_kernel_free a b ha m hm hw'
  exact ⟨fun k => congrArg Subtype.val (hp k),fun k => congrArg Subtype.val (hq k)⟩

end SelmerRank.HigherRecord
