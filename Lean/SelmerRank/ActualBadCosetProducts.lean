import SelmerRank.RepresentationBadCosetProduct

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem HomogeneousDiscriminant.local_eval_ne_zero {n e : ℕ} (D : HomogeneousDiscriminant n e)
    (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K) :
    D.eval (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))≠0 := by
  change MvPolynomial.eval _ (D.poly (LocalIntegers v))≠0
  rw [← D.eval_map]
  intro hz
  have h := congrArg (LocalIntegers v).subtype hz
  change (algebraMap K (LocalField v)) ((algebraMap (𝓞 K) K) (D.eval x))=0 at h
  exact hx ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mp
    ((map_eq_zero_iff _ (algebraMap K (LocalField v)).injective).mp h))

theorem quadricIntegralPolynomialValue_eq_disc (v : FinitePrime K) (a : Fin 20→LocalIntegers v) :
    integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a=quadricDiscriminant a := by
  rw [integralPolynomialValue,MvPolynomial.eval₂_eq_eval_map,quadricDiscriminantPolynomial_map,
    quadricDiscriminantPolynomial_eval]

theorem pfaffianIntegralPolynomialValue_eq_disc (v : FinitePrime K) (a : Fin 50→LocalIntegers v) :
    integralPolynomialValue v pfaffianDiscriminantPolynomial a=pfaffianDiscriminant a := by
  rw [integralPolynomialValue,MvPolynomial.eval₂_eq_eval_map,pfaffianDiscriminantPolynomial_eval]

theorem quadricBadOrder_local_bound (x : Fin 20→𝓞 K) (hx : quadricDeltaStarData.eval x≠0)
    (v : FinitePrime K) (hv : v∈idealPrimeSupport (quadricDeltaStarData.badIdeal x)) :
    let a := fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)
    integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0 ∧
      quadricDiscriminantOrder v a≤quadricDeltaStarData.badOrder x v := by
  let a := fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)
  have he := quadricDeltaStarData.local_eval_ne_zero x hx v
  change quadricDeltaStarData.eval a≠0 at he
  rw [quadricDeltaStarData_eval,← quadricIntegralPolynomialValue_eq_disc v a] at he
  have h := (mul_ne_zero_iff.mp he).2
  refine ⟨h,?_⟩
  rw [quadricDeltaStarData.badOrder_eq_localNatOrder x hx v hv]
  change quadricDiscriminantOrder v a≤localNatOrder v (quadricDeltaStarData.eval a)
  rw [quadricDeltaStarData_eval,← quadricIntegralPolynomialValue_eq_disc v a,localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero_iff.mp he).1 h]
  unfold quadricDiscriminantOrder
  omega

theorem pfaffianBadOrder_local_bound (hD : FisherPfaffianDiscriminantInput)
    (x : Fin 50→𝓞 K) (hx : (pfaffianScaledDiscriminantData hD).eval x≠0)
    (v : FinitePrime K) (hv : v∈idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal x)) :
    let a := fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)
    integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0 ∧
      pfaffianDiscriminantOrder v a≤(pfaffianScaledDiscriminantData hD).badOrder x v := by
  let a := fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)
  have he := (pfaffianScaledDiscriminantData hD).local_eval_ne_zero x hx v
  change (pfaffianScaledDiscriminantData hD).eval a≠0 at he
  rw [pfaffianScaledDiscriminantData_eval,← pfaffianIntegralPolynomialValue_eq_disc v a] at he
  have h := (mul_ne_zero_iff.mp he).2
  refine ⟨h,?_⟩
  rw [(pfaffianScaledDiscriminantData hD).badOrder_eq_localNatOrder x hx v hv]
  change pfaffianDiscriminantOrder v a≤localNatOrder v ((pfaffianScaledDiscriminantData hD).eval a)
  rw [pfaffianScaledDiscriminantData_eval,← pfaffianIntegralPolynomialValue_eq_disc v a,
    localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero_iff.mp he).1 h]
  unfold pfaffianDiscriminantOrder
  omega

/-- Product of the actual level-four admissible cosets over the
support of the bad ideal in the manuscript's scaled normalization. -/
theorem quadricBadCosetProduct_bound (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C : ℕ,0<C ∧ ∀ x : Fin 20→𝓞 K,quadricDeltaStarData.eval x≠0→
      Finite (∀ v : idealPrimeSupport (quadricDeltaStarData.badIdeal x),
        admissibleQuadricCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))) ∧
      (Nat.card (∀ v : idealPrimeSupport (quadricDeltaStarData.badIdeal x),
        admissibleQuadricCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))):ℝ)≤
        ((quadricDeltaStarData.badIdeal x).val.absNorm:ℝ)^C := by
  obtain ⟨C,hC,h⟩ := admissibleQuadricCosets_card (K:=K) hs
  refine ⟨C,hC,?_⟩
  intro x hx
  apply badIdeal_localCosets_product (C:=C) quadricDeltaStarData x
    (fun v=>↥(admissibleQuadricCosets v (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))))
  intro v hv
  let a := fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)
  obtain ⟨ha,hn⟩ := quadricBadOrder_local_bound x hx v hv
  obtain ⟨hfin,hcard⟩ := h v a ha
  refine ⟨hfin,hcard.trans ?_⟩
  exact Nat.pow_le_pow_right (by have hp := primeNorm_pos v; change (0:ℝ)<(v.asIdeal.absNorm:ℝ) at hp; exact_mod_cast hp) (Nat.mul_le_mul_left C hn)

/-- Product of actual level-five admissible cosets over the support
of the scaled bad ideal, with the explicit published Fisher inputs. -/
theorem pfaffianBadCosetProduct_bound (hs : PfaffianFiniteDiagonalStabilizerInput)
    (hI : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput) :
    ∃ C : ℕ,0<C ∧ ∀ x : Fin 50→𝓞 K,(pfaffianScaledDiscriminantData hD).eval x≠0→
      Finite (∀ v : idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal x),
        admissiblePfaffianCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))) ∧
      (Nat.card (∀ v : idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal x),
        admissiblePfaffianCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))):ℝ)≤
        (((pfaffianScaledDiscriminantData hD).badIdeal x).val.absNorm:ℝ)^C := by
  obtain ⟨C,hC,h⟩ := admissiblePfaffianCosets_card (K:=K) hs hI
  refine ⟨C,hC,?_⟩
  intro x hx
  apply badIdeal_localCosets_product (C:=C) (pfaffianScaledDiscriminantData hD) x
    (fun v=>↥(admissiblePfaffianCosets v (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))))
  intro v hv
  let a := fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)
  obtain ⟨ha,hn⟩ := pfaffianBadOrder_local_bound hD x hx v hv
  obtain ⟨hfin,hcard⟩ := h v a ha
  refine ⟨hfin,hcard.trans ?_⟩
  exact Nat.pow_le_pow_right (by have hp := primeNorm_pos v; change (0:ℝ)<(v.asIdeal.absNorm:ℝ) at hp; exact_mod_cast hp) (Nat.mul_le_mul_left C hn)

end SelmerRank
