import SelmerRank.HigherQuadricStep
import SelmerRank.HigherQuadricMinor
import SelmerRank.HigherLocalColumn
import SelmerRank.QuadricHomogeneousData
import SelmerRank.HigherRecordLocal

/-! Transfer the first-coordinate lifting step to a primitive
point of the original pair of quadrics. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherLocalModels
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem first_quadric_step (Q P : Fin 2 → Matrix (Fin 4) (Fin 4) (LocalIntegers v))
    (hs : ∀ i, (Q i).transpose = Q i) (hq : ∀ i, Q i 0 0 = 0)
    (hd : (quadricResolventQuartic (Q 0) (Q 1)).discInvariant ≠ 0)
    (j : ℕ) (hj : 4*localNatOrder v (quadricResolventQuartic (Q 0) (Q 1)).discInvariant +
      2*localNatOrder v (4:LocalIntegers v) + 1 ≤ j)
    (h : ∀ i r k, Q i r k - P i r k ∈ localResidueIdeal v j) :
    ∃ t : Fin 4 → LocalIntegers v, t ≠ 0 ∧ ∀ i, t ⬝ᵥ (P i *ᵥ t) = 0 := by
  obtain ⟨r,k,hk⟩ := quadric_minor v (Q 0) (Q 1) (hs 0) (hs 1) (hq 0) (hq 1) hd
  let a := Q 0 r 0*Q 1 k 0 - Q 0 k 0*Q 1 r 0
  have ha : a ≠ 0 := fun e => hk (by rw [show Q 0 r 0*Q 1 k 0 - Q 0 k 0*Q 1 r 0 = 0 from e]; exact zero_mem _)
  have ho := mt (order_iff v a ha _).mpr hk
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have h₄ : (4:LocalIntegers v) ≠ 0 := by
    intro e
    have he := congrArg (LocalIntegers v).subtype e
    norm_num at he
  have hl : (firstJacobian Q ![r,k]).det ≠ 0 := by rw [first_det Q hs]; exact mul_ne_zero h₄ ha
  have hm : 2*localNatOrder v (firstJacobian Q ![r,k]).det+1 ≤ j := by
    rw [first_det Q hs,localNatOrder_mul_of_ne_zero v _ _ h₄ ha]
    omega
  obtain ⟨hp,he⟩ := first_jacobian_order v Q P j h ![r,k] hl (by omega)
  apply first_lift v P ![r,k] hp
  intro i
  apply localResidueIdeal_antitone' v (n:=j) (by rw [he]; exact hm)
  have hi := h i 0 0
  rw [hq,zero_sub] at hi
  exact neg_mem_iff.mp hi


theorem quadric_column (Q P : Fin 2 → Matrix (Fin 4) (Fin 4) (LocalIntegers v))
    (hs : ∀ i, (Q i).transpose = Q i)
    (t : Fin 4 → LocalIntegers v) (h : ∀ i, t ⬝ᵥ (Q i *ᵥ t) = 0)
    (k : Fin 4) (ht : t k = 1)
    (hd : (quadricResolventQuartic (Q 0) (Q 1)).discInvariant ≠ 0)
    (j : ℕ) (hj : 4*localNatOrder v (quadricResolventQuartic (Q 0) (Q 1)).discInvariant +
      2*localNatOrder v (4:LocalIntegers v) + 1 ≤ j)
    (he : ∀ i r s, Q i r s - P i r s ∈ localResidueIdeal v j) :
    ∃ u : Fin 4 → LocalIntegers v, u ≠ 0 ∧ ∀ i, u ⬝ᵥ (P i *ᵥ u) = 0 := by
  obtain ⟨A,hA,hcol⟩ := integral_column v t k ht
  let T := fun (B : Fin 2 → Matrix (Fin 4) (Fin 4) (LocalIntegers v)) i => A.transpose * B i * A
  have hq : ∀ i, (T Q i).transpose = T Q i := by
    intro i
    simp [T,transpose_mul,hs,mul_assoc]
  have h₀ : ∀ i, T Q i 0 0 = 0 := by
    intro i
    have hh := h i
    simp only [T,Matrix.mul_apply,transpose_apply,hcol,dotProduct,mulVec] at hh ⊢
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa [Finset.mul_sum,mul_assoc] using hh
  have hu : (quadricResolventQuartic (T Q 0) (T Q 1)).discInvariant =
      A.det^12 * (quadricResolventQuartic (Q 0) (Q 1)).discInvariant := by
    apply (show Function.Injective (LocalIntegers v).subtype from Subtype.val_injective)
    rw [map_mul,map_pow,←BinaryQuartic.map_discInvariant,←BinaryQuartic.map_discInvariant,
      quadricResolventQuartic_map,quadricResolventQuartic_map,RingHom.map_det]
    let φ := (LocalIntegers v).subtype
    let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    have eq := quadricPairTransform_relative_discriminant (Q 0 |>.map φ) (Q 1 |>.map φ)
      1 (A.map φ) (by rw [det_one]; exact one_ne_zero)
    have he (i : Fin 2) : (T Q i).map φ = (A.map φ).transpose * (Q i).map φ * A.map φ := by
      ext r s
      simp [T,Matrix.mul_apply,Matrix.map_apply]
    rw [he,he]
    simpa [quadricPairTransform,φ] using eq
  have hd' : (quadricResolventQuartic (T Q 0) (T Q 1)).discInvariant ≠ 0 := by
    rw [hu]
    exact mul_ne_zero (pow_ne_zero _ hA.ne_zero) hd
  have hj' : 4*localNatOrder v (quadricResolventQuartic (T Q 0) (T Q 1)).discInvariant +
      2*localNatOrder v (4:LocalIntegers v) + 1 ≤ j := by
    rw [hu,localNatOrder_mul_of_ne_zero v _ _ (pow_ne_zero _ hA.ne_zero) hd]
    have hunit : localNatOrder v (A.det^12) = 0 := by
      have h₁ : (1:LocalIntegers v) ∈ localResidueIdeal v (localNatOrder v (A.det^12)) :=
        (localResidueIdeal_order_iff_dvd v _ (pow_ne_zero _ hA.ne_zero) _).mpr (hA.pow 12).dvd
      rw [mem_localResidueIdeal,OneMemClass.coe_one,map_one,residueThreshold,
        ←WithZero.exp_zero,WithZero.exp_le_exp] at h₁
      omega
    rw [hunit,zero_add]
    exact hj
  have hc : ∀ i r s, T Q i r s - T P i r s ∈ localResidueIdeal v j := by
    intro i r s
    rw [←Ideal.Quotient.eq]
    let φ := Ideal.Quotient.mk (localResidueIdeal v j)
    have ep : (Q i).map φ = (P i).map φ := Matrix.ext fun a b => Ideal.Quotient.eq.mpr (he i a b)
    have hmap : (T Q i).map φ = (T P i).map φ := by simp [T,Matrix.map_mul,ep]
    exact congrArg (fun B => B r s) hmap
  obtain ⟨u,hu₀,hu'⟩ := first_quadric_step v _ _ hq h₀ hd' j hj' hc
  refine ⟨A *ᵥ u,?_,fun i => ?_⟩
  · intro e
    apply hu₀
    have hz := congrArg (fun s => A.adjugate *ᵥ s) e
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left hA.ne_zero
  · have e := hu' i
    dsimp only [T] at e
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose] at e
    exact e


theorem quadric_precision_oneway (x y : Fin 20 → LocalIntegers v)
    (hx : quadricDeltaStarData.eval x ≠ 0) (j : ℕ)
    (hj : 4*(1+localNatOrder v (quadricDeltaStarData.eval x)) ≤ j)
    (h : localVectorCongruent v x y j)
    (hs : solubleFour ((LocalIntegers v).subtype ∘ x)) :
    solubleFour ((LocalIntegers v).subtype ∘ y) := by
  obtain ⟨u,hu,hq⟩ := hs
  obtain ⟨t,k,b,hb,ht,he⟩ := primitive_vector v u hu
  let φ := (LocalIntegers v).subtype
  have hm (z : Fin 20 → LocalIntegers v) (i : Fin 2) :
      quadricTensor (φ ∘ z) i = (quadricTensor z i).map φ := by
    ext r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;> rfl
  have hv (z : Fin 20 → LocalIntegers v) (a : Fin 4 → LocalIntegers v) (i : Fin 2) :
      φ (a ⬝ᵥ (quadricTensor z i *ᵥ a)) =
        (φ ∘ a) ⬝ᵥ (quadricTensor (φ ∘ z) i *ᵥ (φ ∘ a)) := by
    rw [hm]
    simp [dotProduct,mulVec,Matrix.map_apply]
  have h₀ : ∀ i, t ⬝ᵥ (quadricTensor x i *ᵥ t) = 0 := by
    intro i
    apply (show Function.Injective φ from Subtype.val_injective)
    rw [hv,map_zero,show φ ∘ t = b • u from funext he,
      mulVec_smul,smul_dotProduct,dotProduct_smul,hq i,smul_zero,smul_zero]
  rw [quadricDeltaStarData_eval] at hx hj
  have hd := (mul_ne_zero_iff.mp hx).2
  have h₄ : (4:LocalIntegers v) ≠ 0 := by
    let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    intro e
    have hh := congrArg φ e
    rw [map_ofNat,map_zero] at hh
    exact (by norm_num : (4:LocalField v) ≠ 0) hh
  have hc : localNatOrder v (4:LocalIntegers v) ≤ localNatOrder v (314928:LocalIntegers v) := by
    apply (order_iff v _ (mul_ne_zero_iff.mp hx).1 _).mp
    apply (localResidueIdeal_order_iff_dvd v _ h₄ _).mpr
    exact ⟨78732,by norm_num⟩
  rw [localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero_iff.mp hx).1 hd] at hj
  have hp : ∀ i r s, quadricTensor x i r s - quadricTensor y i r s ∈ localResidueIdeal v j := by
    intro i r s
    have hc := quadricTensor_congruent v x y j h i r s
    change localValuation v (quadricTensor (φ ∘ x) i r s - quadricTensor (φ ∘ y) i r s) ≤ _ at hc
    rw [hm,hm] at hc
    exact hc
  obtain ⟨a,ha,ha'⟩ := quadric_column v (quadricTensor x) (quadricTensor y) (quadricTensor_symmetric x)
    t h₀ k ht hd j (by
      change 4*localNatOrder v (quadricDiscriminant x)+2*localNatOrder v (4:LocalIntegers v)+1 ≤ j
      omega) hp
  refine ⟨φ ∘ a,fun e => ha (funext fun i => Subtype.ext (congrFun e i)),fun i => ?_⟩
  rw [←hv,ha',map_zero]


theorem soluble_precision_four :
    SolublePrecision (D:=quadricDeltaStarData) (K:=K) (fun _ => solubleFour) 4 := by
  intro v x y hx he
  let j := 4*(1+localNatOrder v (quadricDeltaStarData.eval x))
  have h : quadricDeltaStarData.eval x - quadricDeltaStarData.eval y ∈ localResidueIdeal v j := by
    have hp := integralPolynomialValue_congruent v quadricDeltaStarData.polynomial x y j he
    rw [integralPolynomialValue,integralPolynomialValue,MvPolynomial.eval₂_eq_eval_map,
      MvPolynomial.eval₂_eq_eval_map] at hp
    exact hp
  obtain ⟨hy,ho⟩ := localNatOrder_eq_of_congruent v hx j (by unfold j; omega) h
  exact ⟨quadric_precision_oneway v x y hx j le_rfl he,
    quadric_precision_oneway v y x hy j (by rw [ho]) (localVectorCongruent_symm v he)⟩

end SelmerRank.HigherRecord
