import SelmerRank.HigherQuadraticLift
import SelmerRank.HigherMinorOrders
import SelmerRank.RepresentationSpanCongruence
import SelmerRank.HigherLocalModels

/-! Three signed Pfaffians at the first coordinate vector, with
the Jacobian computed from the perturbed model. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {R : Type} [CommRing R]

def pfRows (x : Fin 50 → R) (s : Fin 3 → Fin 5) (i : Fin 3) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j k => pfaffianOrderedCoefficient x ((![4,3,2] : Fin 3 → Fin 5) i) (s j) (s k)

def pfJacobian (x : Fin 50 → R) (s : Fin 3 → Fin 5) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => pfaffianDerivativeCoefficient x ((![4,3,2] : Fin 3 → Fin 5) i) (s j) 0

theorem pfJacobian_det (x : Fin 50 → R) (a : R)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (i j k : Fin 5) :
    (pfJacobian x ![i,j,k]).det = -(a^3 * (Matrix.of ![pivotRow x i,pivotRow x j,pivotRow x k]).det) := by
  simp [pfJacobian,Matrix.det_fin_three,pivot_derivative x a hM]
  ring

theorem pfJacobian_order (x y : Fin 50 → LocalIntegers v) (j : ℕ)
    (h : localVectorCongruent v x y j) (s : Fin 3 → Fin 5)
    (hd : (pfJacobian x s).det ≠ 0) (hj : localNatOrder v (pfJacobian x s).det < j) :
    (pfJacobian y s).det ≠ 0 ∧ localNatOrder v (pfJacobian y s).det = localNatOrder v (pfJacobian x s).det := by
  apply localNatOrder_eq_of_congruent v hd j hj
  rw [←Ideal.Quotient.eq]
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  have e : (pfJacobian x s).map φ = (pfJacobian y s).map φ := by
    ext i k
    simp only [Matrix.map_apply,pfJacobian,of_apply,←pfaffianDerivativeCoefficient_map]
    rw [show (fun i => φ (x i)) = (fun i => φ (y i)) from funext fun i => Ideal.Quotient.eq.mpr (h i)]
  change φ _ = φ _
  rw [RingHom.map_det,RingHom.map_det]
  exact congrArg Matrix.det e


def pfChange (s : Fin 3 → Fin 5) (w : Fin 3 → R) : Fin 5 → R :=
  fun j => (if j = 0 then 1 else 0) + ∑ k, if j = s k then w k else 0

theorem pf_expand (x : Fin 50 → R) (s : Fin 3 → Fin 5) (w : Fin 3 → R) (i : Fin 3) :
    let b := (![4,3,2] : Fin 3 → Fin 5) i
    let t := pfChange s w
    pfaffianOrderedCoefficient x b 0 0 + (pfJacobian x s *ᵥ w) i +
        w ⬝ᵥ (pfRows x s i *ᵥ w) =
      ∑ j, ∑ k, t j * pfaffianOrderedCoefficient x b j k * t k := by
  intro b t
  have hv (f : Fin 5 → R) : ∑ j, t j * f j = f 0 + ∑ k, w k * f (s k) := by
    dsimp only [t,pfChange]
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,zero_mul,one_mul]
    rw [Finset.sum_comm]
    simp
  have he (f : Fin 5 → R) : ∑ j, f j * t j = f 0 + ∑ k, f (s k) * w k := by
    simpa [mul_comm] using hv f
  simp_rw [he]
  rw [Finset.sum_add_distrib,hv]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,hv]
  simp [pfJacobian,pfRows,pfaffianDerivativeCoefficient,mulVec,dotProduct,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,b]
  have hz : (∑ j, ∑ k, w j * (pfaffianOrderedCoefficient x b (s j) (s k) * w k)) =
      ∑ k, (∑ j, w j * pfaffianOrderedCoefficient x b (s j) (s k)) * w k := by
    simp only [Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  dsimp only [b] at hz
  rw [hz]
  simp only [mul_comm (w _) (pfaffianOrderedCoefficient _ _ _ _)]
  abel


theorem pf_eval {F : Type} [Field F] (x : Fin 50 → F) (t : Fin 5 → F) (b : Fin 5) :
    let M := pfaffianEvaluation (pfaffianCoordinateModel x) t
    (∑ j, ∑ k, t j * pfaffianOrderedCoefficient x b j k * t k) =
      (-1)^b.val * pfaffianFour M (b.succAbove 0) (b.succAbove 1) (b.succAbove 2) (b.succAbove 3) := by
  simp only [pfaffianEvaluation,pfaffianFour,pfaffianOrderedCoefficient,pfaffianCoordinateModel,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_sub,mul_add,sub_mul,add_mul]
  ring_nf
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring


theorem pf_point {F : Type} [Field F] (x : Fin 50 → F) (t : Fin 5 → F)
    (hp : pfaffianEvaluation (pfaffianCoordinateModel x) t 0 1 ≠ 0)
    (h : ∀ i : Fin 3, let b := (![4,3,2] : Fin 3 → Fin 5) i
      ∑ j, ∑ k, t j * pfaffianOrderedCoefficient x b j k * t k = 0) :
    HigherLocalModels.pointFive x t := by
  let M := pfaffianEvaluation (pfaffianCoordinateModel x) t
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  simp only [pf_eval] at h₁ h₂ h₃
  have he : pfaffianFour M 0 1 2 3 = 0 := by simpa [M,Fin.succAbove] using h₁
  have hf : pfaffianFour M 0 1 2 4 = 0 := by simpa [M,Fin.succAbove] using h₂
  have hg : pfaffianFour M 0 1 3 4 = 0 := by simpa [M,Fin.succAbove] using h₃
  obtain ⟨h₄,h₅⟩ := pfaffian_pivot_suffices (Units.mk0 (M 0 1) hp)
    (M 0 2) (M 0 3) (M 0 4) (M 1 2) (M 1 3) (M 1 4) (M 2 3) (M 2 4) (M 3 4) he hf hg
  exact ⟨he,hf,hg,h₄,h₅⟩

theorem pf_lift (y : Fin 50 → LocalIntegers v) (s : Fin 3 → Fin 5)
    (hd : (pfJacobian y s).det ≠ 0)
    (hb : ∀ i : Fin 3, pfaffianOrderedCoefficient y ((![4,3,2] : Fin 3 → Fin 5) i) 0 0 ∈
      localResidueIdeal v (2*localNatOrder v (pfJacobian y s).det+1))
    (ha : pfaffianCoordinateMatrices y 0 0 1 ≠ 0)
    (ho : localNatOrder v (pfaffianCoordinateMatrices y 0 0 1) ≤ localNatOrder v (pfJacobian y s).det) :
    HigherLocalModels.solubleFive ((LocalIntegers v).subtype ∘ y) := by
  obtain ⟨w,hw,h⟩ := quadratic_lift v (fun i => pfaffianOrderedCoefficient y
    ((![4,3,2] : Fin 3 → Fin 5) i) 0 0) (pfJacobian y s) (pfRows y s) hd hb
  let t := pfChange s w
  let φ := (LocalIntegers v).subtype
  let a := ∑ j, t j * pfaffianCoordinateMatrices y j 0 1
  have h₀ : pfaffianCoordinateMatrices y 0 0 1 - a ∈
      localResidueIdeal v (localNatOrder v (pfJacobian y s).det+1) := by
    simp only [a,t,pfChange,add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_add_cancel_left]
    apply neg_mem
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hw j)
  have hn := (localNatOrder_eq_of_congruent v ha _ (by omega) h₀).1
  have hp : pfaffianEvaluation (pfaffianCoordinateModel (φ ∘ y)) (φ ∘ t) 0 1 ≠ 0 := by
    have he : pfaffianEvaluation (pfaffianCoordinateModel (φ ∘ y)) (φ ∘ t) 0 1 = φ a := by
      simp only [a,pfaffianEvaluation,pfaffianCoordinateModel,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,Function.comp_apply,map_sum,map_mul]
      rw [show φ ∘ y = (fun i => φ (y i)) from rfl]
      simp only [pfaffianCoordinateMatrices_map,Matrix.map_apply]
    rw [he]
    exact (map_ne_zero_iff φ Subtype.val_injective).mpr hn
  refine ⟨φ ∘ t,fun e => hp (by rw [e]; simp [pfaffianEvaluation]),pf_point _ _ hp (fun i => ?_)⟩
  have he := h i
  rw [pf_expand] at he
  have hf := congrArg φ he
  simp only [map_sum,map_mul,map_zero] at hf
  rw [show (LocalIntegers v).subtype ∘ y = (fun i => φ (y i)) from rfl]
  simp only [Function.comp_apply,pfaffianOrderedCoefficient_map]
  exact hf


theorem pf_step (x y : Fin 50 → LocalIntegers v) (a : LocalIntegers v)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (hx : pfaffianDiscriminant x ≠ 0) (n : ℕ)
    (hn : 3*localNatOrder v (pfaffianDiscriminant x)+1 ≤ n)
    (h : localVectorCongruent v x y n) :
    HigherLocalModels.solubleFive ((LocalIntegers v).subtype ∘ y) := by
  obtain ⟨i,j,k,ha,hD,hp,hd⟩ := pivot_order v x a hM hx
  have hD' : (pfJacobian x ![i,j,k]).det ≠ 0 := by
    rw [pfJacobian_det x a hM]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha) hD)
  have he : localNatOrder v (pfJacobian x ![i,j,k]).det =
      localNatOrder v (a^3*(Matrix.of ![pivotRow x i,pivotRow x j,pivotRow x k]).det) := by
    rw [pfJacobian_det x a hM]
    apply residueThreshold_injective
    rw [←localNatOrder_val v _ (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha) hD)),
      ←localNatOrder_val v _ (mul_ne_zero (pow_ne_zero _ ha) hD),NegMemClass.coe_neg,Valuation.map_neg]
  obtain ⟨hy,ho⟩ := pfJacobian_order v x y n h ![i,j,k] hD' (by omega)
  have hb : pfaffianCoordinateMatrices x 0 0 1 = a := by rw [hM]; rfl
  have hc : a - pfaffianCoordinateMatrices y 0 0 1 ∈ localResidueIdeal v n := by
    rw [←hb]
    exact h 0
  obtain ⟨ha',ho'⟩ := localNatOrder_eq_of_congruent v ha n (by omega) hc
  refine pf_lift v y ![i,j,k] hy (fun l => ?_) ha' (by omega)
  apply localResidueIdeal_antitone' v (n:=n) (by omega)
  rw [←Ideal.Quotient.eq_zero_iff_mem]
  let φ := Ideal.Quotient.mk (localResidueIdeal v n)
  have eq : (fun i => φ (x i)) = (fun i => φ (y i)) := funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [←pfaffianOrderedCoefficient_map,←eq,pfaffianOrderedCoefficient_map]
  have h₀ : pfaffianOrderedCoefficient x ((![4,3,2] : Fin 3 → Fin 5) l) 0 0 = 0 := by
    fin_cases l <;> simp [pfaffianOrderedCoefficient,hM,pivotMatrix,Fin.succAbove]
  rw [h₀,map_zero]

end SelmerRank.HigherRecord
