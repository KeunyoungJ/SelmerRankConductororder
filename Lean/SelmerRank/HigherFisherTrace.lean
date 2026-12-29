import SelmerRank.HigherPfaffianSliceTransfer
import SelmerRank.HigherFisherFormula

/-! The integral invariant pair and the discriminant are supplied by the
trace construction. Only the geometric orbit and the local point
statements remain as the degree-five model inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MvPolynomial Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel WeilPairAction
variable {K : Type} [Field K] [NumberField K]

def FiveLocalPoint (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v : FinitePrime K, v ∉ wildPlaces K → ∀ x : Fin 50 → LocalIntegers v,
    let y := (LocalIntegers v).subtype ∘ x
    pfaffianDiscriminant y ≠ 0 →
    residueThreshold 1 ≤ localValuation v (pfaffianDiscriminant y) →
    ∃ t : Fin 5 → LocalField v, t ≠ 0 ∧ pfaffianCurvePoint (pfaffianCoordinateModel y) t

theorem trace_normalized_relative {F : Type} [Field F] [CharZero F] (P : SliceRing ℤ)
    (d : ℕ) (hd : 0 < d) (c : ℤ) (hc : c ≠ 0) (he : tracePolynomial d = C c * P)
    (x : Fin 50 → F) (g h : Mat 5 F) (hχ : g.det*h.det^2 ≠ 0) :
    pfaffianInvariantEval P (pfaffianVectorTransform x g h) =
      (g.det*h.det^2)^d * pfaffianInvariantEval P x := by
  have hu := trace_power_relative x g h (left_ne_zero_of_mul hχ)
    (fun h₀ => hχ (by rw [h₀,zero_pow (by decide),mul_zero])) d hd
  rw [←trace_polynomial_eval,←trace_polynomial_eval,he] at hu
  unfold pfaffianInvariantEval at hu
  simp only [map_mul,MvPolynomial.map_C,eval_C,Int.coe_castRingHom] at hu
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hc : (c:F) ≠ 0)
  unfold pfaffianInvariantEval
  rw [hu,mul_left_comm]

theorem trace_normalized_section {F : Type} [Field F] [CharZero F] (a b : SliceRing ℤ)
    (ha : tracePolynomial 4 = C (85120:ℤ) * a)
    (hb : tracePolynomial 6 = C (13132800:ℤ) * b)
    (A B : F) :
    pfaffianInvariantEval a (SectionKernel.pfaffianSection A B) = -48*A ∧
    pfaffianInvariantEval b (SectionKernel.pfaffianSection A B) = -864*B := by
  have h := trace_short_section A B
  rw [ha,hb] at h
  unfold pfaffianInvariantEval at h
  simp only [map_mul,MvPolynomial.map_C,eval_C,Int.coe_castRingHom,Int.cast_ofNat] at h
  constructor
  · apply mul_left_cancel₀ (show (85120:F) ≠ 0 by norm_num)
    unfold pfaffianInvariantEval
    rw [h.1]
    ring
  · apply mul_left_cancel₀ (show (13132800:F) ≠ 0 by norm_num)
    unfold pfaffianInvariantEval
    rw [h.2]
    ring


theorem trace_disc_eval {R : Type} [CommRing R] (Δ : SliceRing ℤ)
    (hΔ : pfaffianDiscriminantPolynomial = C (32:ℤ) * Δ) (x : Fin 50 → R) :
    pfaffianDiscriminant x = 32 * pfaffianInvariantEval Δ x := by
  rw [←pfaffianDiscriminantPolynomial_eval,hΔ]
  unfold pfaffianInvariantEval
  simp only [map_mul,MvPolynomial.map_C,eval_C,Int.coe_castRingHom,Int.cast_ofNat]

theorem fisher_formula_of_orbit_and_point (ho : BhargavaHoPfaffianOrbit) (hl : FiveLocalPoint K) :
    FisherFiveFormula K := by
  obtain ⟨a,b,Δ,ha,hb,hΔ,he⟩ := trace_integral_invariants
  have hn : Δ ≠ 0 := by
    intro hz
    have h := trace_disc_eval Δ hΔ (SectionKernel.pfaffianSection (1:ℤ) 1)
    rw [hz,pfaffianSection_discriminant] at h
    norm_num [pfaffianInvariantEval] at h
  refine ⟨a,b,Δ,hn,he,?_,?_,?_,?_⟩
  · intro F _ _ _ x hx
    have h : pfaffianDiscriminant x ≠ 0 := by
      rw [trace_disc_eval Δ hΔ]
      exact mul_ne_zero (by norm_num) hx
    obtain ⟨A,B,g,k,hχ,heq⟩ := ho F x h
    refine ⟨A,B,g,k,hχ,fun u => ?_⟩
    rw [←pfaffian_form_transform,heq,fisher_five_section]
  · intro F _ _ _ x g k hχ
    exact ⟨trace_normalized_relative _ _ (by decide) _ (by decide) ha x g k hχ,
      trace_normalized_relative _ _ (by decide) _ (by decide) hb x g k hχ⟩
  · intro F _ _ _ A B
    exact trace_normalized_section _ _ ha hb A B
  · intro v hv x y hy ho'
    let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    have hw := hv
    rw [mem_wildPlaces] at hw
    have h₂ := (coeffOrder_two_three v hw).1
    have ht : localValuation v (2:LocalField v) = 1 := by
      rw [←map_ofNat (algebraMap K _) 2,localValuation_algebraMap_exp v (by norm_num),
        h₂,neg_zero,WithZero.exp_zero]
    refine hl v hv x ?_ ?_
    · rw [trace_disc_eval Δ hΔ]
      exact mul_ne_zero (by norm_num) hy
    · rw [trace_disc_eval Δ hΔ,map_mul,show (32:LocalField v) = 2^5 by norm_num,map_pow,ht,
        one_pow,one_mul]
      exact ho'

end SelmerRank.HigherRecord
