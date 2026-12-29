import SelmerRank.RepresentationValuationSeries
import SelmerRank.LocalIdealSeries

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def representationWeightedMass (e : ℝ) (u : FinitePrime K → ℕ → ℝ)
    (v : FinitePrime K) (j : ℕ) : ℝ :=
  primeNorm v^((j:ℝ)/(4*e))*u v j

def representationValuationTail (e : ℝ) (u : FinitePrime K → ℕ → ℝ)
    (v : FinitePrime K) : ℝ :=
  ∑' j : ℕ, representationWeightedMass e u v (j+1)

theorem representationWeightedMass_nonneg (e : ℝ) (u : FinitePrime K → ℕ → ℝ)
    (v : FinitePrime K) (j : ℕ) (h : 0 ≤ u v j) :
    0 ≤ representationWeightedMass e u v j :=
  mul_nonneg (Real.rpow_nonneg (primeNorm_pos v).le _) h

theorem representationWeightedMass_summable (e C : ℝ) (he : 0 < e) (_hC : 0 ≤ C)
    (u : FinitePrime K → ℕ → ℝ) (v : FinitePrime K)
    (h₀ : ∀ j, 0 ≤ u v j) (h : ∀ j, u v j ≤ C*primeNorm v^(-(j:ℝ)/e)) :
    Summable (representationWeightedMass e u v) := by
  have hq := primeNorm_pos v
  have hR : |primeNorm v^(-3/(4*e))| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (primeNorm_gt_one v) (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (h₀ j)) _
    ((summable_geometric_of_abs_lt_one hR).mul_left C)
  intro j
  change primeNorm v^((j:ℝ)/(4*e))*u v j ≤ _
  refine (mul_le_mul_of_nonneg_left (h j) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hq.le,← mul_assoc,mul_comm (primeNorm v^((j:ℝ)/(4*e))) C,
    mul_assoc,← Real.rpow_add hq]
  congr 2
  field_simp
  ring

theorem representationValuationTail_bound (e C : ℝ) (he : 0 < e) (hC : 0 ≤ C)
    (u : FinitePrime K → ℕ → ℝ) (v : FinitePrime K)
    (h₀ : ∀ j, 0 ≤ u v j)
    (h : ∀ j, representationWeightedMass e u v (j+1) ≤
      C*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*e)))^j) :
    representationValuationTail e u v ≤
      (C/(1-(2:ℝ)^(-1/(8*e)))) / primeNorm v^(5/4:ℝ) := by
  have hq := primeNorm_pos v
  have hR : |primeNorm v^(-1/(8*e))| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (primeNorm_gt_one v) (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hR' : primeNorm v^(-1/(8*e)) ≤ (2:ℝ)^(-1/(8*e)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (primeNorm_two_le v) (div_neg_of_neg_of_pos (by norm_num) (by positivity)).le
  have h₂ : (2:ℝ)^(-1/(8*e)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hs := (summable_geometric_of_abs_lt_one hR).mul_left (C*primeNorm v^(-5/4:ℝ))
  have hu := Summable.of_nonneg_of_le (fun j => mul_nonneg
    (Real.rpow_nonneg hq.le _) (h₀ (j+1))) h hs
  unfold representationValuationTail
  refine (hu.tsum_le_tsum h hs).trans ?_
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one hR]
  calc
    _ ≤ C*primeNorm v^(-5/4:ℝ)*(1-(2:ℝ)^(-1/(8*e)))⁻¹ :=
      mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith) (by linarith)).mpr
        (by linarith)) (by positivity)
    _ = _ := by
      rw [show (-5/4:ℝ) = -(5/4) by ring,Real.rpow_neg hq.le]
      ring

/-- The total valuation mass may contain arbitrary finite exceptional
places. Deep bounds there suffice for local convergence. Away from them,
the singular and smooth weighted bounds give absolute prime summability. -/
theorem representationValuationTail_summable (e C : ℝ) (he : 0 < e) (hC : 0 ≤ C)
    (u : FinitePrime K → ℕ → ℝ) (h₀ : ∀ v j, 0 ≤ u v j)
    (bad : Finset (FinitePrime K))
    (h : ∀ v ∉ bad, ∀ j, representationWeightedMass e u v (j+1) ≤
       C*primeNorm v^(-5/4:ℝ)*(primeNorm v^(-1/(8*e)))^j) :
    Summable (representationValuationTail e u) := by
  let B := C/(1-(2:ℝ)^(-1/(8*e)))
  let g := fun v : FinitePrime K => B/primeNorm v^(5/4:ℝ)
  have hg : Summable g := by
    simpa [g,div_eq_mul_inv] using (primeNorm_series (K:=K) (s:=5/4) (by norm_num)).mul_left B
  let f := fun v : FinitePrime K => if v ∈ bad then representationValuationTail e u v else g v
  have hev : ∀ᶠ v : FinitePrime K in cofinite, v ∉ bad :=
    eventually_cofinite.mpr (bad.finite_toSet.subset (fun v hv => Finset.mem_coe.mpr (not_not.mp hv)))
  have hf : Summable f := hg.congr_cofinite (hev.mono fun v hv => (ite_eq_right hv).symm)
  apply Summable.of_nonneg_of_le (fun v => tsum_nonneg fun j =>
    representationWeightedMass_nonneg e u v (j+1) (h₀ v (j+1))) _ hf
  intro v
  by_cases hv : v ∈ bad
  · rw [show f v = representationValuationTail e u v from ite_eq_left hv]
    exact le_rfl
  · rw [show f v = g v from ite_eq_right hv]
    exact representationValuationTail_bound e C he hC u v (h₀ v) (h v hv)

def representationIdealMass (u : FinitePrime K → ℕ → ℝ)
    (I : NonzeroIntegralIdeal K) : ℝ :=
  ∏ v ∈ idealPrimeSupport I, u v (idealPrimeMultiplicity I v)

theorem representationIdealSeries_summable (e : ℝ) (u : FinitePrime K → ℕ → ℝ)
    (h₀ : ∀ v j, 0 ≤ u v j)
    (hlocal : ∀ v, Summable (representationWeightedMass e u v))
    (hprime : Summable (representationValuationTail e u)) :
    Summable (fun I : NonzeroIntegralIdeal K => (I.val.absNorm:ℝ)^(1/(4*e)) *
      representationIdealMass u I) := by
  let f := fun a : LocalExponentList K =>
    ∏ v : a.1, representationWeightedMass e u v (a.2 v+1)
  have hnonneg : ∀ a, 0 ≤ f a := fun a =>
    Finset.prod_nonneg fun v _ => representationWeightedMass_nonneg e u v (a.2 v+1) (h₀ v (a.2 v+1))
  have hs : Summable f := by
    rw [summable_sigma_of_nonneg hnonneg]
    have h (S : Finset (FinitePrime K)) : HasSum
        (fun a : S → ℕ => f ⟨S,a⟩) (∏ v ∈ S, representationValuationTail e u v) := by
      have hh := hasSum_pi_product
        (fun v : S => fun j => representationWeightedMass e u v (j+1))
        (fun v => (summable_nat_add_iff 1).mpr (hlocal v))
        (fun v j => representationWeightedMass_nonneg e u v (j+1) (h₀ v (j+1)))
      change HasSum _ (∏ v ∈ S.attach, representationValuationTail e u v) at hh
      rw [Finset.prod_attach] at hh
      exact hh
    refine ⟨fun S => (h S).summable,?_⟩
    simp_rw [(h _).tsum_eq]
    exact summable_finsetProd_of_summable_nonneg (fun v =>
      tsum_nonneg fun j => representationWeightedMass_nonneg e u v (j+1) (h₀ v (j+1))) hprime
  apply (hs.comp_injective idealExponentList_injective).congr
  intro I
  have he (T : Finset (FinitePrime K)) : (∏ v ∈ T, primeNorm v^(idealPrimeMultiplicity I v))^(1/(4*e)) =
      ∏ v ∈ T, (primeNorm v^(idealPrimeMultiplicity I v))^(1/(4*e)) := by
    induction T using Finset.induction with
    | empty => simp
    | insert v T hv ih =>
      rw [Finset.prod_insert hv,Finset.prod_insert hv,Real.mul_rpow (pow_nonneg (primeNorm_pos v).le _)
        (Finset.prod_nonneg fun w _ => pow_nonneg (primeNorm_pos w).le _),ih]
  symm
  rw [idealNorm_prod,he]
  unfold representationIdealMass
  rw [← Finset.prod_mul_distrib]
  change _ = ∏ v ∈ (idealPrimeSupport I).attach,
    representationWeightedMass e u v (idealPrimeMultiplicity I v-1+1)
  rw [Finset.prod_attach (idealPrimeSupport I) (fun v =>
    representationWeightedMass e u v (idealPrimeMultiplicity I v-1+1))]
  apply Finset.prod_congr rfl
  intro v hv
  have hv' := (mem_idealPrimeSupport I v).mp hv
  rw [show idealPrimeMultiplicity I v-1+1 = idealPrimeMultiplicity I v by omega,
    representationWeightedMass,← Real.rpow_natCast_mul (primeNorm_pos _).le]
  congr 2
  ring

end SelmerRank
