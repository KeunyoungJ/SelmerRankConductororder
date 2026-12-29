import SelmerRank.PairLocalData
import SelmerRank.PairSieveExpansion

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem integralContent_norm_orders (c : IntegralContent K) :
    (c.val.absNorm:ℝ) = orderProduct (contentAt c) := by
  let C : NFFractionalIdeal K := c.val
  have hn : C ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero c.property)
  let S := (eventually_cofinite.mp (contentAt_cofinite c)).toFinset
  have hs (v : FinitePrime K) (hv : v ∉ S) : contentAt c v = 0 := by
    by_contra h
    exact hv ((eventually_cofinite.mp (contentAt_cofinite c)).mem_toFinset.mpr h)
  have he : C = ∏ v ∈ S, (v.asIdeal:NFFractionalIdeal K)^(contentAt c v) := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hn]
    exact finprod_eq_prod_of_mulSupport_subset _ (by
      intro v hv
      by_contra hh
      exact hv (by simp [C,show FractionalIdeal.count K v (c.val:NFFractionalIdeal K) = 0 from hs v hh]))
  rw [orderProduct_eq_prod _ S hs,← show (FractionalIdeal.absNorm C:ℝ) = c.val.absNorm by
    rw [FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast],he]
  simp only [map_prod,map_zpow₀,FractionalIdeal.coeIdeal_absNorm,Rat.cast_prod,Rat.cast_zpow,
    Rat.cast_natCast,primeNorm]

def sieveBad (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) :
    Finset (FinitePrime K) :=
  (show {v : FinitePrime K | ¬ (contentAt c v = 0 ∧ quotientExponent hC E v = 0)}.Finite from
    ((eventually_cofinite.mp (contentAt_cofinite c)).union
      (eventually_cofinite.mp (quotientExponent_cofinite hC E))).subset
      (by intro v hv; simpa only [Set.mem_union,Set.mem_ofPred_eq,not_and_or] using hv)).toFinset

@[simp] theorem mem_sieveBad (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (v : FinitePrime K) :
    v ∈ sieveBad hC E c ↔ ¬ (contentAt c v = 0 ∧ quotientExponent hC E v = 0) :=
  Set.Finite.mem_toFinset _

def sievePositive (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) :
    Finset (FinitePrime K) :=
  (sieveBad hC E c).filter (fun v => contentAt c v = 0)

theorem sievePositive_subset (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) :
    sievePositive hC E c ⊆ sieveBad hC E c := Finset.filter_subset _ _

@[simp] theorem mem_sievePositive (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (v : FinitePrime K) :
    v ∈ sievePositive hC E c ↔ contentAt c v = 0 ∧ quotientExponent hC E v ≠ 0 := by
  simp [sievePositive]
  tauto

theorem sieveBad_actual (hC : LocalConductorInput K) (a c : IntegralContent K) (p : Pair K)
    (v : FinitePrime K)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) :
    v ∈ sieveBad hC (pairClass p) c ↔
      prescribedLocalPair a c p v h ∉ localQuotientStratum hC v 0 := by
  rw [prescribedLocalPair_stratum, mem_sieveBad]

theorem sievePositive_actual (hC : LocalConductorInput K) (a c : IntegralContent K) (p : Pair K)
    (v : FinitePrime K)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) :
    v ∈ sievePositive hC (pairClass p) c ↔
      ∃ j : ℕ, 0 < j ∧ prescribedLocalPair a c p v h ∈ localQuotientStratum hC v j := by
  simp only [mem_sievePositive,prescribedLocalPair_stratum]
  constructor
  · rintro ⟨hc,hj⟩
    exact ⟨_,Nat.pos_of_ne_zero hj,hc,rfl⟩
  · rintro ⟨j,hj,hc,rfl⟩
    exact ⟨hc,hj.ne'⟩

theorem sievePositive_eq_bad_iff (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K) :
    sievePositive hC E c = sieveBad hC E c ↔ c = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    have hc : (c.val:NFFractionalIdeal K) = 1 := by
      apply fractionalIdeal_eq_of_counts (FractionalIdeal.coeIdeal_ne_zero.mpr
        (nonZeroDivisors.ne_zero c.property)) one_ne_zero
      intro v
      rw [FractionalIdeal.count_one]
      by_contra hv
      have hm : v ∈ sieveBad hC E c := (mem_sieveBad _ _ _ _).mpr fun hh => hv hh.1
      rw [← h,mem_sievePositive] at hm
      exact hv hm.1
    apply FractionalIdeal.coeIdeal_injective' (S := (𝓞 K)⁰) (P := K) le_rfl
    change (c.val:NFFractionalIdeal K) = ((1:Ideal (𝓞 K)):NFFractionalIdeal K)
    rw [show ((1:Ideal (𝓞 K)):NFFractionalIdeal K) = 1 from (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K).map_one]
    exact hc
  · rintro rfl
    ext v
    simp [contentAt,FractionalIdeal.count_one]

def sievePositiveNorm (hC : LocalConductorInput K) (E : IsoClass K) (I : Finset (FinitePrime K)) : ℝ :=
  ∏ v ∈ I, primeNorm v ^ quotientExponent hC E v

def sieveTermNorm (hC : LocalConductorInput K) (E : IsoClass K)
    (I J : Finset (FinitePrime K)) : ℝ :=
  sievePositiveNorm hC E I * primeSetNorm J

theorem sieveTermNorm_le (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    {I J : Finset (FinitePrime K)} (hi : I ⊆ sievePositive hC E c) (hj : J ⊆ sieveBad hC E c \ I) :
    sieveTermNorm hC E I J ≤ (c.val.absNorm:ℝ) * ((conductorQuotientIdeal hC E).absNorm:ℝ) := by
  let f : FinitePrime K → ℤ := fun v => (if v ∈ I then (quotientExponent hC E v:ℤ) else 0) +
    (if v ∈ J then 1 else 0)
  let g : FinitePrime K → ℤ := fun v => contentAt c v + quotientExponent hC E v
  have hc := contentAt_cofinite c
  have hk := quotientExponent_cofinite hC E
  have hf : ∀ᶠ v in cofinite, f v = 0 := by
    filter_upwards [(eventually_cofinite.mpr (by convert I.finite_toSet using 1; ext v; simp) : ∀ᶠ v in cofinite, v ∉ I), (eventually_cofinite.mpr (by convert J.finite_toSet using 1; ext v; simp) : ∀ᶠ v in cofinite, v ∉ J)] with v hi hj
    simp [f,hi,hj]
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    filter_upwards [hc,hk] with v hc hk
    simp [g,hc,hk]
  have hfg : ∀ v, f v ≤ g v := by
    intro v
    have hn := contentAt_nonneg c v
    by_cases hv : v ∈ I
    · have hh := (mem_sievePositive _ _ _ _).mp (hi hv)
      have hnJ : v ∉ J := fun h => (Finset.mem_sdiff.mp (hj h)).2 hv
      simp [f,g,hv,hnJ,hn]
    · by_cases hv' : v ∈ J
      · have hh := (mem_sieveBad _ _ _ _).mp (Finset.mem_sdiff.mp (hj hv')).1
        simp [f,g,hv,hv'] at *
        omega
      · simp [f,g,hv,hv']
        positivity
  have h₁ : sieveTermNorm hC E I J = orderProduct f := by
    unfold sieveTermNorm sievePositiveNorm primeSetNorm
    rw [orderProduct_add _ _ (by
      filter_upwards [(eventually_cofinite.mpr (by convert I.finite_toSet using 1; ext v; simp) : ∀ᶠ v in cofinite, v ∉ I)] with v hv; simp [hv])
      (by filter_upwards [(eventually_cofinite.mpr (by convert J.finite_toSet using 1; ext v; simp) : ∀ᶠ v in cofinite, v ∉ J)] with v hv; simp [hv]),
      orderProduct_indicator,orderProduct_indicator]
    simp
  rw [h₁,integralContent_norm_orders,conductorQuotientIdeal,idealOfOrders_norm _ hk,
    ← orderProduct_add _ _ hc (hk.mono fun v h => by simp [h])]
  exact orderProduct_mono f g hf hg hfg

end SelmerRank
