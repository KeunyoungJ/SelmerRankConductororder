import SelmerRank.QuadricForbiddenPatterns
import SelmerRank.QuarticFirstOrder
import SelmerRank.HigherLowResolvent

/-! A scalar multiple of a square has discriminant vanishing through
first order. This also covers the zero quartic. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R]

theorem square_invariants (a b c α : R) :
    let f := (squareQuadraticQuartic a b c).scaleCoeffs α
    let u := α*(b^2-4*a*c)
    f.I = u^2 ∧ f.J = -2*u^3 ∧ ∀ i, f.gradientJ i = -3*u*f.gradientI i := by
  dsimp only
  constructor
  · simp [BinaryQuartic.I,squareQuadraticQuartic,BinaryQuartic.scaleCoeffs]
    ring
  constructor
  · simp [BinaryQuartic.J,squareQuadraticQuartic,BinaryQuartic.scaleCoeffs]
    ring
  intro i
  fin_cases i <;> simp [BinaryQuartic.gradientI,BinaryQuartic.gradientJ,squareQuadraticQuartic,
    BinaryQuartic.scaleCoeffs] <;> ring

theorem square_first_order (a b c α t : R) (ht : t^2 = 0) (h : Fin 5 → R) :
    (((squareQuadraticQuartic a b c).scaleCoeffs α).addDirection t h).discInvariant = 0 := by
  let f := (squareQuadraticQuartic a b c).scaleCoeffs α
  let u := α*(b^2-4*a*c)
  obtain ⟨hI,hJ,hg⟩ := square_invariants a b c α
  have he : dotProduct f.gradientJ h = -3*u*dotProduct f.gradientI h := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show f.gradientJ i = -3*u*f.gradientI i from hg i,mul_assoc]
  change (f.addDirection t h).discInvariant = 0
  rw [BinaryQuartic.discInvariant,BinaryQuartic.I_addDirection_squareZero _ _ _ ht,
    BinaryQuartic.J_addDirection_squareZero _ _ _ ht,hI,hJ,he]
  change 4*(u^2+t*dotProduct f.gradientI h)^3-(-2*u^3+t*(-3*u*dotProduct f.gradientI h))^2 = 0
  ring_nf
  simp [ht,show t^3=0 by rw [pow_succ,ht,zero_mul]]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem square_congruent_disc (f : BinaryQuartic (LocalIntegers v)) (a b c α : LocalIntegers v)
    (h : ∀ i, f.coeffs i - ((squareQuadraticQuartic a b c).scaleCoeffs α).coeffs i ∈
      localResidueIdeal v 1) : f.discInvariant ∈ localResidueIdeal v 2 := by
  let π : LocalIntegers v := ⟨localUniformizerPow v 1,(localUniformizerPow_value v 1).trans_le (residueThreshold_lt_one (by decide)).le⟩
  have hπ : π ≠ 0 := fun e => localUniformizerPow_nonzero v _ (congrArg Subtype.val e)
  have ho : localNatOrder v π = 1 := by
    have e := localNatOrder_val v π hπ
    change localValuation v (localUniformizerPow v 1) = _ at e
    rw [localUniformizerPow_value,residueThreshold,residueThreshold,WithZero.exp_inj] at e
    omega
  let g := (squareQuadraticQuartic a b c).scaleCoeffs α
  have hh (i : Fin 5) : ∃ y, f.coeffs i - g.coeffs i = π*y := by
    apply (localResidueIdeal_order_iff_dvd v π hπ _).mp
    rw [ho]
    exact h i
  choose u hu using hh
  let φ := Ideal.Quotient.mk (localResidueIdeal v 2)
  have ht : (φ π)^2 = 0 := by
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact localResidueIdeal_sq_le v 1 (Ideal.pow_mem_pow (by rw [localResidueIdeal_iff]; exact Or.inr ho.ge) 2)
  have he : f.map φ = ((squareQuadraticQuartic (φ a) (φ b) (φ c)).scaleCoeffs (φ α)).addDirection (φ π) (φ ∘ u) := by
    apply (Function.LeftInverse.injective (f:=BinaryQuartic.coeffs) (g:=BinaryQuartic.ofCoeffs)
      BinaryQuartic.ofCoeffs_coeffs)
    rw [BinaryQuartic.addDirection,BinaryQuartic.coeffs_ofCoeffs]
    funext i
    have hi := congrArg φ (hu i)
    rw [map_sub,map_mul,sub_eq_iff_eq_add,add_comm] at hi
    rw [show (f.map φ).coeffs i = φ (f.coeffs i) by fin_cases i <;> rfl,hi]
    have e : φ (g.coeffs i) = ((squareQuadraticQuartic (φ a) (φ b) (φ c)).scaleCoeffs (φ α)).coeffs i := by
      fin_cases i <;> simp [g,BinaryQuartic.coeffs,BinaryQuartic.scaleCoeffs,squareQuadraticQuartic,map_ofNat]
    rw [e]
    rfl
  rw [←Ideal.Quotient.eq_zero_iff_mem,←f.map_discInvariant,he]
  exact square_first_order _ _ _ _ _ ht _

theorem square_from_corner {F : Type} [Field F] [CharZero F] (Q P : Matrix (Fin 4) (Fin 4) F)
    (hQ : ∀ i j : Fin 4, i.val<2 → j.val<2 → Q i j=0)
    (hP : ∀ i j : Fin 4, i.val<2 → j.val<2 → P i j=0)
    (hQs : Q.transpose=Q) (hPs : P.transpose=P) :
    quadricResolventQuartic Q P =
      squareQuadraticQuartic (4*(Q 0 2*Q 1 3-Q 0 3*Q 1 2))
        (4*(Q 0 2*P 1 3+P 0 2*Q 1 3-Q 0 3*P 1 2-P 0 3*Q 1 2))
        (4*(P 0 2*P 1 3-P 0 3*P 1 2)) := by
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [quadricResolventQuartic_eval,quadricResolvent,squareQuadraticQuartic_eval]
  rw [determinant_zero_corner (x • Q+y • P) (fun i j hi hj => by
    simp [hQ i j hi hj,hP i j hi hj]) (by rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,hQs,hPs])]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem square_corner_integral (Q P : Matrix (Fin 4) (Fin 4) (LocalIntegers v))
    (hQ : ∀ i j : Fin 4, i.val<2 → j.val<2 → Q i j=0)
    (hP : ∀ i j : Fin 4, i.val<2 → j.val<2 → P i j=0)
    (hQs : Q.transpose=Q) (hPs : P.transpose=P) :
    ∃ a b c, quadricResolventQuartic Q P = squareQuadraticQuartic a b c := by
  let φ := (LocalIntegers v).subtype
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have he := square_from_corner (Q.map φ) (P.map φ)
    (fun i j hi hj => by rw [Matrix.map_apply,hQ i j hi hj,map_zero])
    (fun i j hi hj => by rw [Matrix.map_apply,hP i j hi hj,map_zero])
    (by rw [←Matrix.transpose_map,hQs]) (by rw [←Matrix.transpose_map,hPs])
  rw [←quadricResolventQuartic_map] at he
  refine ⟨4*(Q 0 2*Q 1 3-Q 0 3*Q 1 2),
    4*(Q 0 2*P 1 3+P 0 2*Q 1 3-Q 0 3*P 1 2-P 0 3*Q 1 2),
    4*(P 0 2*P 1 3-P 0 3*P 1 2),?_⟩
  apply (Function.LeftInverse.injective (f:=BinaryQuartic.coeffs) (g:=BinaryQuartic.ofCoeffs)
      BinaryQuartic.ofCoeffs_coeffs)
  funext i
  apply Subtype.val_injective
  change φ _ = φ _
  rw [show φ ((quadricResolventQuartic Q P).coeffs i) = ((quadricResolventQuartic Q P).map φ).coeffs i by
    fin_cases i <;> rfl,he]
  fin_cases i <;> simp [squareQuadraticQuartic,BinaryQuartic.coeffs,map_ofNat]

theorem low_corner (Q P : Matrix (Fin 4) (Fin 4) (LocalIntegers v))
    (hQ : ∀ i j : Fin 4, i.val<2 → j.val<2 → Q i j ∈ localResidueIdeal v 1)
    (hP : ∀ i j : Fin 4, i.val<2 → j.val<2 → P i j ∈ localResidueIdeal v 1)
    (hQs : Q.transpose=Q) (hPs : P.transpose=P) :
    (quadricResolventQuartic Q P).discInvariant ∈ localResidueIdeal v 2 := by
  let C := fun M : Matrix (Fin 4) (Fin 4) (LocalIntegers v) =>
    Matrix.of fun i j => if i.val < 2 ∧ j.val < 2 then 0 else M i j
  have hc (M : Matrix (Fin 4) (Fin 4) (LocalIntegers v)) (h : M.transpose=M) :
      (C M).transpose = C M := by
    ext i j
    simp [C,and_comm,show M j i = M i j from congrFun (congrFun h i) j]
  obtain ⟨a,b,c,h⟩ := square_corner_integral v (C Q) (C P)
    (fun i j hi hj => by simp only [C,Matrix.of_apply,ite_eq_left (And.intro hi hj)]) (fun i j hi hj => by simp only [C,Matrix.of_apply,ite_eq_left (And.intro hi hj)]) (hc Q hQs) (hc P hPs)
  let φ := Ideal.Quotient.mk (localResidueIdeal v 1)
  have he (M : Matrix (Fin 4) (Fin 4) (LocalIntegers v))
      (hm : ∀ i j : Fin 4, i.val<2 → j.val<2 → M i j ∈ localResidueIdeal v 1) :
      M.map φ = (C M).map φ := by
    ext i j
    by_cases h₀ : i.val < 2 ∧ j.val < 2
    · simp only [C,Matrix.map_apply,Matrix.of_apply,ite_eq_left h₀,map_zero,show φ (M i j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hm _ _ h₀.1 h₀.2)]
    · simp only [C,Matrix.map_apply,Matrix.of_apply,ite_eq_right h₀]
  have h₁ : (quadricResolventQuartic Q P).map φ = (squareQuadraticQuartic a b c).map φ := by
    rw [←h,quadricResolventQuartic_map,quadricResolventQuartic_map,he Q hQ,he P hP]
  apply square_congruent_disc v _ a b c 1
  intro i
  have h₂ : (squareQuadraticQuartic a b c).scaleCoeffs 1 = squareQuadraticQuartic a b c := by
    simp [BinaryQuartic.scaleCoeffs]
  rw [h₂,←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  have h₃ := congrFun (congrArg BinaryQuartic.coeffs h₁) i
  fin_cases i <;> exact h₃

end SelmerRank.HigherRecord
