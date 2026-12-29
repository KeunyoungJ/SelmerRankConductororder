import SelmerRank.LocalEulerProduct

set_option autoImplicit false
noncomputable section
open Filter
open scoped NumberField Classical Topology

namespace SelmerRank

theorem hasSum_pi_product_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (f i)) (hpos : ∀ i j, 0 ≤ f i j) :
    HasSum (fun a : Fin n → ℕ => ∏ i, f i (a i)) (∏ i, ∑' j, f i j) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    have hg := ih g (fun i => hf i.succ) (fun i j => hpos i.succ j)
    have hmul := (hf 0).hasSum.mul hg ((hf 0).mul_of_nonneg hg.summable
      (hpos 0) (fun a => Finset.prod_nonneg (fun i _ => hpos i.succ (a i))))
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff.mp
    refine hmul.congr_fun ?_
    intro a
    simp [Fin.prod_univ_succ,g,Fin.consEquiv]

theorem hasSum_pi_product {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable (f i)) (hpos : ∀ i j, 0 ≤ f i j) :
    HasSum (fun a : ι → ℕ => ∏ i, f i (a i)) (∏ i, ∑' j, f i j) := by
  let e := (Fintype.equivFin ι).symm
  let g := fun i : Fin (Fintype.card ι) => f (e i)
  have h := hasSum_pi_product_fin g (fun i => hf (e i)) (fun i j => hpos (e i) j)
  rw [← Fintype.prod_equiv e (fun i => ∑' j, g i j) (fun i => ∑' j, f i j) (fun _ => rfl)]
  apply (Equiv.piCongrLeft (fun _ : ι => ℕ) e).hasSum_iff.mp
  refine h.congr_fun ?_
  intro a
  symm
  apply Fintype.prod_equiv e
  intro i
  simp [g,Equiv.piCongrLeft]

variable {K : Type} [Field K] [NumberField K]

abbrev LocalExponentList (K : Type) [Field K] [NumberField K] :=
  Σ S : Finset (FinitePrime K), S → ℕ

def weightedLocalList (hC : LocalConductorInput K) (s : ℝ) (a : LocalExponentList K) : ℝ :=
  ∏ v : a.1, weightedLocalDensity hC s v (a.2 v+1)

theorem weightedLocalList_nonneg (hC : LocalConductorInput K) (s : ℝ) (a : LocalExponentList K) :
    0 ≤ weightedLocalList hC s a :=
  Finset.prod_nonneg (fun v _ => weightedLocalDensity_nonneg hC s v _)

theorem weightedLocalList_summable (hC : LocalConductorInput K) {s : ℝ} (hs : s < 1) :
    Summable (weightedLocalList hC s) := by
  rw [summable_sigma_of_nonneg (weightedLocalList_nonneg hC s)]
  have h (S : Finset (FinitePrime K)) : HasSum
      (fun a : S → ℕ => weightedLocalList hC s ⟨S,a⟩)
      (∏ v ∈ S, weightedLocalTail hC s v) := by
    have hh := hasSum_pi_product (fun v : S => fun j => weightedLocalDensity hC s v (j+1))
      (fun v => (summable_nat_add_iff 1).mpr (weightedLocalDensity_summable hC hs v))
      (fun v j => weightedLocalDensity_nonneg hC s v _)
    change HasSum _ (∏ v ∈ S.attach, weightedLocalTail hC s v) at hh
    rw [Finset.prod_attach] at hh
    exact hh
  refine ⟨fun S => (h S).summable,?_⟩
  simp_rw [(h _).tsum_eq]
  exact summable_finsetProd_of_summable_nonneg (weightedLocalTail_nonneg hC s)
    (weightedLocalTail_summable hC hs)

abbrev NonzeroIntegralIdeal (K : Type) [Field K] [NumberField K] :=
  {I : Ideal (𝓞 K) // I ≠ 0}

def idealPrimeMultiplicity (I : NonzeroIntegralIdeal K) (v : FinitePrime K) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I.val).factors

theorem idealPrimeMultiplicity_cofinite (I : NonzeroIntegralIdeal K) :
    ∀ᶠ v in cofinite, idealPrimeMultiplicity I v = 0 := by
  have h := Associates.finite_factors I.property
  filter_upwards [h] with v hv
  exact_mod_cast hv

def idealPrimeSupport (I : NonzeroIntegralIdeal K) : Finset (FinitePrime K) :=
  (eventually_cofinite.mp (idealPrimeMultiplicity_cofinite I)).toFinset

@[simp] theorem mem_idealPrimeSupport (I : NonzeroIntegralIdeal K) (v : FinitePrime K) :
    v ∈ idealPrimeSupport I ↔ idealPrimeMultiplicity I v ≠ 0 := Set.Finite.mem_toFinset _

theorem idealPrimeMultiplicity_injective :
    Function.Injective (idealPrimeMultiplicity : NonzeroIntegralIdeal K → FinitePrime K → ℕ) := by
  intro I J he
  apply Subtype.ext
  rw [← Ideal.finprod_heightOneSpectrum_factorization I.property,← Ideal.finprod_heightOneSpectrum_factorization J.property]
  apply congrArg finprod
  funext v
  change v.asIdeal^idealPrimeMultiplicity I v = v.asIdeal^idealPrimeMultiplicity J v
  rw [congrFun he v]

def idealExponentList (I : NonzeroIntegralIdeal K) : LocalExponentList K :=
  ⟨idealPrimeSupport I, fun v => idealPrimeMultiplicity I v-1⟩

theorem idealExponentList_injective : Function.Injective (idealExponentList : NonzeroIntegralIdeal K → LocalExponentList K) := by
  intro I J h
  apply idealPrimeMultiplicity_injective
  funext v
  have he : idealPrimeSupport I = idealPrimeSupport J := congrArg Sigma.fst h
  by_cases hv : v ∈ idealPrimeSupport I
  · have hv' : v ∈ idealPrimeSupport J := he ▸ hv
    have hx : idealPrimeMultiplicity I v - 1 = idealPrimeMultiplicity J v - 1 := by
      have hh := congrArg (fun a : LocalExponentList K =>
        if h : v ∈ a.1 then a.2 ⟨v,h⟩ else 0) h
      change (if _ : v ∈ idealPrimeSupport I then idealPrimeMultiplicity I v-1 else 0) =
        (if _ : v ∈ idealPrimeSupport J then idealPrimeMultiplicity J v-1 else 0) at hh
      rwa [dite_eq_left hv,dite_eq_left hv'] at hh
    have h₁ := (mem_idealPrimeSupport I v).mp hv
    have h₂ := (mem_idealPrimeSupport J v).mp hv'
    omega
  · have hv' : v ∉ idealPrimeSupport J := he ▸ hv
    simp only [mem_idealPrimeSupport,not_not] at hv hv'
    rw [hv,hv']

theorem idealNorm_prod (I : NonzeroIntegralIdeal K) :
    (I.val.absNorm : ℝ) = ∏ v ∈ idealPrimeSupport I, primeNorm v^(idealPrimeMultiplicity I v) := by
  have he : I.val = idealOfOrders (idealPrimeMultiplicity I) := (Ideal.finprod_heightOneSpectrum_factorization I.property).symm
  rw [he,idealOfOrders_eq_prod _ (idealPrimeSupport I) (fun v hv => by simpa using hv)]
  simp [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow,primeNorm]

def idealLocalDensity (hC : LocalConductorInput K) (I : NonzeroIntegralIdeal K) : ℝ :=
  ∏ v ∈ idealPrimeSupport I, localDensity hC v (idealPrimeMultiplicity I v)

theorem idealWeightedDensity_eq (hC : LocalConductorInput K) (s : ℝ) (I : NonzeroIntegralIdeal K) :
    (I.val.absNorm : ℝ)^s * idealLocalDensity hC I =
      weightedLocalList hC s (idealExponentList I) := by
  have he (T : Finset (FinitePrime K)) : (∏ v ∈ T, primeNorm v^(idealPrimeMultiplicity I v))^s =
      ∏ v ∈ T, (primeNorm v^(idealPrimeMultiplicity I v))^s := by
    induction T using Finset.induction with
    | empty => simp
    | insert v T hv ih =>
      rw [Finset.prod_insert hv,Finset.prod_insert hv,Real.mul_rpow (pow_nonneg (primeNorm_pos v).le _)
        (Finset.prod_nonneg (fun w _ => pow_nonneg (primeNorm_pos w).le _)),ih]
  rw [idealNorm_prod,he]
  unfold idealLocalDensity weightedLocalList
  rw [← Finset.prod_mul_distrib]
  change _ = ∏ v ∈ (idealPrimeSupport I).attach, weightedLocalDensity hC s v (idealPrimeMultiplicity I v-1+1)
  rw [Finset.prod_attach (idealPrimeSupport I) (fun v => weightedLocalDensity hC s v (idealPrimeMultiplicity I v-1+1))]
  apply Finset.prod_congr rfl
  intro v hv'
  have hv := (mem_idealPrimeSupport I v).mp hv'
  rw [show idealPrimeMultiplicity I v-1+1 = idealPrimeMultiplicity I v by omega,
    weightedLocalDensity,← Real.rpow_natCast_mul (primeNorm_pos _).le,mul_comm s]

/-- The coefficient series in H eq:series, indexed by actual nonzero integral ideals. -/
theorem idealLocalDensity_summable (hC : LocalConductorInput K) {s : ℝ} (hs : s < 1) :
    Summable (fun I : NonzeroIntegralIdeal K => (I.val.absNorm:ℝ)^s * idealLocalDensity hC I) := by
  exact ((weightedLocalList_summable hC hs).comp_injective idealExponentList_injective).congr
    (fun I => (idealWeightedDensity_eq hC s I).symm)

end SelmerRank
