import SelmerRank.QuarticAdjointDiagonal

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField IsDedekindDomain
open scoped Classical MatrixGroups NumberField BigOperators nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticBeta_localAdjoint_bound (q : QuarticAdelicClass K)
    (g : quarticBetaGroup q) (v : FinitePrime K)
    (X : Matrix (Fin 2) (Fin 2) (LocalField v)) (hX : ∀ i j,localValuation v (X i j)≤1)
    (i j : Fin 2) :
    localValuation v (projectiveAdjoint (rationalQuarticLocalMap v g.val).unop X i j)≤
      WithZero.exp (2*contentAt (chosenContent (quarticAdelicChosenClass q)) v) := by
  let n := contentAt (chosenContent (quarticAdelicChosenClass q)) v
  let t := quarticClassLocalDiagonal (quarticAdelicChosenClass q) v
  let b := quarticUpperPGL t 0
  let p := rationalQuarticLocalMap v g.val
  let u := b*p*b⁻¹
  have hu : u∈localQuarticU v := by
    have h := g.property
    change (quarticAdelicNormalizedBeta q*quarticAdelicDiagonal g.val*
      (quarticAdelicNormalizedBeta q)⁻¹) ∈quarticAdelicU at h
    exact h v
  have hp : p.unop=b.unop*u.unop*b.unop⁻¹ := by
    dsimp [u]
    group
  have hn : 0≤n := contentAt_nonneg _ _
  have ht : localValuation v (t:LocalField v)=WithZero.exp (-n) :=
    quarticClassLocalDiagonal_value _ _
  have h₁ := quarticAdjoint_diagonal_inv_bound v t n 0 hn ht X
    (fun i j=>by rw [WithZero.exp_zero]; exact hX i j)
  simp only [zero_add] at h₁
  have h₂ := localQuarticU_adjoint_bound v u hu t n ht _ h₁
  have h₃ := quarticAdjoint_diagonal_bound v t n n hn ht _ h₂ i j
  change localValuation v (projectiveAdjoint p.unop X i j)≤WithZero.exp (2*n)
  rw [hp,projectiveAdjoint_mul,projectiveAdjoint_mul]
  simpa only [two_mul] using h₃

theorem quarticBeta_adjoint_mem (q : QuarticAdelicClass K) (g : quarticBetaGroup q)
    (i j r s : Fin 2) :
    projectiveAdjoint g.val.unop (Matrix.single i j 1) r s ∈(quarticCoefficientIdeal q 0).val := by
  let x : K := projectiveAdjoint g.val.unop (Matrix.single i j 1) r s
  change x∈(quarticCoefficientIdeal q 0).val
  rw [fractionalIdeal_mem_iff_orders _ (quarticCoefficientIdeal q 0).ne_zero]
  by_cases hx : x=0
  · exact Or.inl hx
  · right
    intro v
    let φ := algebraMap K (LocalField v)
    have hX (a b : Fin 2) : localValuation v ((Matrix.single i j (1:LocalField v)) a b)≤1 := by
      simp only [Matrix.single_apply]
      split_ifs <;> simp
    have h := quarticBeta_localAdjoint_bound q g v (Matrix.single i j 1) hX r s
    have he : φ x=projectiveAdjoint (rationalQuarticLocalMap v g.val).unop
        (Matrix.single i j 1) r s := by
      have H := projectiveAdjoint_map φ g.val.unop (Matrix.single i j 1)
      rw [Matrix.map_single,map_one] at H
      exact congrFun (congrFun H r) s
    rw [←he,localValuation_algebraMap_exp v hx,WithZero.exp_le_exp] at h
    rw [quarticCoefficientIdeal_count,show quarticCoefficientExponent 0=(-2:ℤ) by rfl]
    omega

end SelmerRank
