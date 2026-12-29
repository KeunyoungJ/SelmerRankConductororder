import SelmerRank.RepresentationWeightTail
import SelmerRank.RepresentationBadCosetProduct
import SelmerRank.QuarticRecordTail
import SelmerRank.IntegralPolynomialPrimeSupport

/-! Compare the very same finite-place record truncation used in the
product Haar estimate with integral representation points. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Filter
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
variable (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

def diagonalVector (x : Fin (n+1)→𝓞 K) : AdelicVectors K (n+1) :=
  fun v i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)

theorem diagonalVector_eval_ne (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K) :
    D.eval (diagonalVector x v)≠0 := by
  change MvPolynomial.eval (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)) (D.poly _)≠0
  rw [←D.eval_map]
  intro hz
  have h := congrArg (fun y : LocalIntegers v=>(y:LocalField v)) hz
  change algebraMap K (LocalField v) (algebraMap (𝓞 K) K (D.eval x))=0 at h
  exact hx ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mp
    ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mp h))

theorem diagonalVector_order (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K) :
    localNatOrder v (D.eval (diagonalVector x v)) =
      (coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat := by
  change localNatOrder v (MvPolynomial.eval (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)) (D.poly _))=_
  rw [←D.eval_map]
  exact localNatOrder_globalInteger v _ hx

theorem diagonalVector_deep_finite (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    {v : FinitePrime K | diagonalVector x v∈D.deepRegion v 2}.Finite := by
  apply (eventually_cofinite.mp (coeffOrder_cofinite (algebraMap (𝓞 K) K (D.eval x)))).subset
  intro v hv
  have h := ((localResidueIdeal_iff v 2 _).mp hv).resolve_left (D.diagonalVector_eval_ne x hx v)
  rw [D.diagonalVector_order x hx] at h
  change coeffOrder v (algebraMap (𝓞 K) K (D.eval x)) ≠ 0
  omega

theorem diagonalVector_active_norm (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    primeSetNorm (D.activePrimes S (diagonalVector x)) ≤
      orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x))) := by
  let A := D.activePrimes S (diagonalVector x)
  have hA (v : FinitePrime K) (hv : v∈A) :
      1≤coeffOrder v (algebraMap (𝓞 K) K (D.eval x)) := by
    have hd := (D.activePrimes_mem S (diagonalVector x) (D.diagonalVector_deep_finite x hx) v).mp hv
    have h := ((localResidueIdeal_iff v 2 _).mp hd.1).resolve_left (D.diagonalVector_eval_ne x hx v)
    rw [D.diagonalVector_order x hx] at h
    omega
  have hfin : ∀ᶠ v in cofinite,v∉A := eventually_cofinite.mpr (by convert A.finite_toSet using 1; ext v; simp)
  have he := orderProduct_mono (fun v=>if v∈A then (1:ℤ) else 0)
    (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x)))
    (hfin.mono fun v hv=>by simp [hv]) (coeffOrder_cofinite _) (fun v=>by
      by_cases hv : v∈A
      · simpa [hv] using hA v hv
      · simpa [hv] using globalInteger_coeffOrder_nonneg v (D.eval x))
  rw [orderProduct_indicator] at he
  simpa [primeSetNorm,A] using he

theorem selectedIdeal_norm_mono (x : AdelicVectors K (n+1))
    {T U : Finset (FinitePrime K)} (h : T⊆U) :
    (D.selectedIdeal S x T).val.absNorm≤(D.selectedIdeal S x U).val.absNorm := by
  have he : ((D.selectedIdeal S x T).val.absNorm:ℝ)≤(D.selectedIdeal S x U).val.absNorm := by
    change ((idealOfOrders (D.selectedOrder S x T)).absNorm:ℝ)≤
      (idealOfOrders (D.selectedOrder S x U)).absNorm
    rw [idealOfOrders_norm _ (D.selectedOrder_cofinite S x T),
      idealOfOrders_norm _ (D.selectedOrder_cofinite S x U)]
    apply orderProduct_mono
    · exact (D.selectedOrder_cofinite S x T).mono fun _ hv=>by rw [hv]; rfl
    · exact (D.selectedOrder_cofinite S x U).mono fun _ hv=>by rw [hv]; rfl
    · intro v
      unfold selectedOrder
      split
      · rename_i hv
        rw [ite_eq_left (Finset.mem_union.mpr ((Finset.mem_union.mp hv).imp_right (fun hT=>h hT)))]
      · positivity
  exact_mod_cast he

theorem weightError_of_small (Y : ℝ)
    (f : AdelicVectors K (n+1)→Finset (FinitePrime K)→ℝ) (x : AdelicVectors K (n+1))
    (h : ((D.selectedIdeal S x (D.activePrimes S x)).val.absNorm:ℝ)≤Y) :
    D.weightError S Y f x=0 := by
  have he : ((D.activePrimes S x).powerset.filter
      (fun T=>((D.selectedIdeal S x T).val.absNorm:ℝ)≤Y))=(D.activePrimes S x).powerset := by
    apply Finset.filter_eq_self.mpr
    intro T hT
    have hle : ((D.selectedIdeal S x T).val.absNorm:ℝ)≤(D.selectedIdeal S x (D.activePrimes S x)).val.absNorm := by
      exact_mod_cast D.selectedIdeal_norm_mono S x (Finset.mem_powerset.mp hT)
    exact hle.trans h
  unfold weightError truncatedWeight
  rw [he,recordDifference_exact,sub_self,abs_zero,ENNReal.ofReal_zero]

theorem weightError_le_three_pow (Y : ℝ)
    (f : AdelicVectors K (n+1)→Finset (FinitePrime K)→ℝ)
    (hf : ∀ x J,|f x J|≤1) (x : AdelicVectors K (n+1)) :
    D.weightError S Y f x≤ENNReal.ofReal ((3:ℝ)^(D.activePrimes S x).card) := by
  let A := D.activePrimes S x
  let B := A.powerset.filter (fun T=>Y<((D.selectedIdeal S x T).val.absNorm:ℝ))
  have hB : B⊆A.powerset := Finset.filter_subset _ _
  have he : f x A-D.truncatedWeight S Y f x=∑ T∈B,recordDifference (f x) T := by
    have h := Finset.sum_filter_add_sum_filter_not A.powerset
      (fun T=>((D.selectedIdeal S x T).val.absNorm:ℝ)≤Y) (recordDifference (f x))
    rw [recordDifference_exact] at h
    rw [show A.powerset.filter (fun T=>¬((D.selectedIdeal S x T).val.absNorm:ℝ)≤Y)=B from by
      ext T; simp [B,not_le]] at h
    change _-(∑ T∈A.powerset.filter (fun T=>((D.selectedIdeal S x T).val.absNorm:ℝ)≤Y),
      recordDifference (f x) T)=_
    linarith
  unfold weightError
  change ENNReal.ofReal |f x A-D.truncatedWeight S Y f x|≤_
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ T∈B,|recordDifference (f x) T| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T∈B,(2:ℝ)^T.card := Finset.sum_le_sum fun T _=>recordDifference_abs _ T (fun J _=>hf x J)
    _ ≤ ∑ T∈A.powerset,(2:ℝ)^T.card := Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _=>by positivity)
    _ = 3^A.card := by
      induction A using Finset.induction_on with
      | empty=>simp
      | insert a A ha ih =>
        rw [Finset.sum_powerset_insert ha,Finset.card_insert_of_notMem ha,pow_succ]
        have h : (∑ T∈A.powerset,(2:ℝ)^(insert a T).card)=2*(∑ T∈A.powerset,(2:ℝ)^T.card) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.card_insert_of_notMem (fun h=>ha (Finset.mem_powerset.mp hT h)),pow_succ,mul_comm]
        rw [h,ih]
        ring

/-- The actual pointwise error has the same full record cutoff as the
Haar estimate, and its absolute cost is subpower in the discriminant norm. -/
theorem diagonalVector_weightError (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (x : Fin (n+1)→𝓞 K) (_hx : D.eval x≠0) (Z Y : ℝ),
      orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x)))≤Z →
      ∀ (w : AdelicVectors K (n+1)→FinitePrime K→ℝ)
        (Ψ : AdelicVectors K (n+1)→Finset (FinitePrime K)→ℝ),
      (∀ y v,|w y v|≤1) → (∀ y J,|Ψ y J|≤1) →
      D.weightError S Y (signedRecordWeight S w Ψ) (diagonalVector x) ≤
        ENNReal.ofReal (C*Z^ε) := by
  obtain ⟨C,hC,h⟩ := three_pow_primeSet_small_exponent (K:=K) ε hε
  refine ⟨C,hC,?_⟩
  intro x hx Z Y hZ w Ψ hw hΨ
  apply (D.weightError_le_three_pow S Y _ (signedRecordWeight_abs S w Ψ hw hΨ) _).trans
  apply ENNReal.ofReal_le_ofReal
  exact (h _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (primeSetNorm_pos _).le ((D.diagonalVector_active_norm S x hx).trans hZ) hε.le) hC.le)

theorem diagonalVector_full_selectedOrder (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (v : FinitePrime K) :
    D.selectedOrder S (diagonalVector x) (D.activePrimes S (diagonalVector x)) v=
      if v∈S ∨ 2≤(coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat then
        (coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat else 0 := by
  have hfin := D.diagonalVector_deep_finite x hx
  have he : diagonalVector x v∈D.deepRegion v 2 ↔
      2≤(coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat := by
    change D.eval (diagonalVector x v)∈localResidueIdeal v 2 ↔ _
    rw [localResidueIdeal_iff,or_iff_right (D.diagonalVector_eval_ne x hx v),D.diagonalVector_order x hx]
  have h : v∈S ∪ D.activePrimes S (diagonalVector x) ↔
      (v∈S ∨ 2≤(coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat) := by
    rw [Finset.mem_union,D.activePrimes_mem S _ hfin v,he]
    tauto
  unfold selectedOrder
  by_cases hv : v∈S ∪ D.activePrimes S (diagonalVector x)
  · rw [ite_eq_left hv,ite_eq_left (h.mp hv),D.diagonalVector_order x hx]
  · rw [ite_eq_right hv,ite_eq_right (mt h.mpr hv)]

/-- The full selected ideal used in the signed expansion is exactly
the square-discriminant record of the geometric sieve at its
exceptional set. -/
theorem diagonalVector_full_selectedIdeal (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    (D.selectedIdeal (D.exceptionalPlaces K) (diagonalVector x)
      (D.activePrimes (D.exceptionalPlaces K) (diagonalVector x))).val=D.squareDiscIdeal x := by
  change idealOfOrders (D.selectedOrder (D.exceptionalPlaces K) (diagonalVector x)
    (D.activePrimes (D.exceptionalPlaces K) (diagonalVector x)))=idealOfOrders (D.squareDiscOrder x)
  congr 1
  funext v
  exact D.diagonalVector_full_selectedOrder (D.exceptionalPlaces K) x hx v

def largeRecordPoints (Y : ℝ) (T : Finset (Fin (n+1)→𝓞 K)) : Finset (Fin (n+1)→𝓞 K) :=
  T.filter (fun x=>Y<((D.selectedIdeal S (diagonalVector x) (D.activePrimes S (diagonalVector x))).val.absNorm:ℝ))

/-- The point-count tail for the very same full selected record yields
the signed weight tail on integral points after a subpower loss. -/
theorem diagonalVector_weightedTail {G : Type} [MeasurableSpace G]
    (μ : Measure G) (F : Set G) (hF : MeasurableSet F)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (T : G→Finset (Fin (n+1)→𝓞 K))
      (w : AdelicVectors K (n+1)→FinitePrime K→ℝ)
      (Ψ : AdelicVectors K (n+1)→Finset (FinitePrime K)→ℝ)
      (Z Y B M η : ℝ) (V : ℝ≥0∞),0<Z→0≤B→0≤M→
      (∀ x v,|w x v|≤1) → (∀ x J,|Ψ x J|≤1) →
      (∀ g∈F,∀ x∈T g,D.eval x≠0 ∧
        orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (D.eval x)))≤B*Z) →
      (∫⁻ g in F,((D.largeRecordPoints S Y (T g)).card:ℝ≥0∞) ∂μ
        ≤ ENNReal.ofReal (M*Z^(5/6-η))*V) →
      ∫⁻ g in F,∑ x∈T g,D.weightError S Y (signedRecordWeight S w Ψ) (diagonalVector x) ∂μ
        ≤ ENNReal.ofReal (C*B^ε*M*Z^(5/6-η+ε))*V := by
  obtain ⟨C,hC,h⟩ := D.diagonalVector_weightError S ε hε
  refine ⟨C,hC,?_⟩
  intro T w Ψ Z Y B M η V hZ hB hM hw hΨ hpoint hcount
  let T₀ := fun g=>D.largeRecordPoints S Y (T g)
  let E := fun x=>D.weightError S Y (signedRecordWeight S w Ψ) (diagonalVector x)
  have he (g : G) : (∑ x∈T g,E x) = ∑ x∈T₀ g,E x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    have hsmall : ((D.selectedIdeal S (diagonalVector x)
        (D.activePrimes S (diagonalVector x))).val.absNorm:ℝ)≤Y := by
      apply le_of_not_gt
      intro hgt
      exact hnot (Finset.mem_filter.mpr ⟨hx,hgt⟩)
    exact D.weightError_of_small S Y _ _ hsmall
  change (∫⁻ g in F,∑ x∈T g,E x ∂μ)≤_
  simp_rw [he]
  exact weightedTail_lintegral_bound μ F T₀ (fun _=>E) Z M (C*B^ε) η ε hZ hM (by positivity) V hcount
    (fun g hg x hx=>by
      have hh := h x (hpoint g hg x (Finset.mem_filter.mp hx).1).1 (B*Z) Y
        (hpoint g hg x (Finset.mem_filter.mp hx).1).2 w Ψ hw hΨ
      rw [Real.mul_rpow hB hZ.le,←mul_assoc] at hh
      exact hh) hF

end SelmerRank.HomogeneousDiscriminant
