import SelmerRank.LocalOrders
import SelmerRank.Selmer

/-!
A conductor ideal built from the tame valuation formula and a bounded
function at primes over six. `actualConductor_exponent_eq` compares each
exponent to the local conductor. The wild bound is uniform in the sample.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def wildPlaces (K : Type) [Field K] [NumberField K] : Finset (FinitePrime K) :=
  (show {v : FinitePrime K | (6 : 𝓞 K) ∈ v.asIdeal}.Finite from
    (smallPrimes_finite K 0).subset (fun _ h => Or.inl h)).toFinset

@[simp] theorem mem_wildPlaces (v : FinitePrime K) :
    v ∈ wildPlaces K ↔ (6 : 𝓞 K) ∈ v.asIdeal := Set.Finite.mem_toFinset _

def oddTame (d : Kˣ) : Finset (FinitePrime K) :=
  (show {v : FinitePrime K | (6 : 𝓞 K) ∉ v.asIdeal ∧ ¬ (2 : ℤ) ∣ ordPrime K v d}.Finite from
    (eventually_cofinite.mp (ordPrime_cofinite d)).subset fun _ hv h => hv.2 (h ▸ dvd_zero _)).toFinset

@[simp] theorem mem_oddTame (d : Kˣ) (v : FinitePrime K) :
    v ∈ oddTame d ↔ (6 : 𝓞 K) ∉ v.asIdeal ∧ ¬ (2 : ℤ) ∣ ordPrime K v d :=
  Set.Finite.mem_toFinset _

def tameAdditiveSet (E : IsoClass K) : Finset (FinitePrime K) :=
  (show {v : FinitePrime K | (6 : 𝓞 K) ∉ v.asIdeal ∧ primitiveMin v E ≠ 0}.Finite from
    (eventually_cofinite.mp (primitiveOrders_cofinite E)).subset fun _ hv h => hv.2 h.1).toFinset

@[simp] theorem mem_tameAdditiveSet (E : IsoClass K) (v : FinitePrime K) :
    v ∈ tameAdditiveSet E ↔ (6 : 𝓞 K) ∉ v.asIdeal ∧ primitiveMin v E ≠ 0 :=
  Set.Finite.mem_toFinset _

/-- Values outside the primes over six are ignored. -/
structure WildExponents (K : Type) [Field K] [NumberField K] where
  f : IsoClass K → FinitePrime K → ℕ
  bound : FinitePrime K → ℕ
  le_bound : ∀ E v, v ∈ wildPlaces K → f E v ≤ bound v

namespace WildExponents

variable (W : WildExponents K)

def exponent (E : IsoClass K) (v : FinitePrime K) : ℕ :=
  if (6 : 𝓞 K) ∈ v.asIdeal then W.f E v else tameFormula v E

theorem exponent_cofinite (E : IsoClass K) :
    ∀ᶠ v : FinitePrime K in cofinite, W.exponent E v = 0 := by
  have hw : ∀ᶠ v : FinitePrime K in cofinite, v ∉ wildPlaces K :=
    eventually_cofinite.mpr (by simp only [not_not]; exact (wildPlaces K).finite_toSet)
  filter_upwards [hw, primitiveOrders_cofinite E] with v hv ho
  simp only [mem_wildPlaces] at hv
  simp [exponent, hv, tameFormula, ho.1, ho.2]

def support (E : IsoClass K) : Finset (FinitePrime K) :=
  (eventually_cofinite.mp (W.exponent_cofinite E)).toFinset

@[simp] theorem mem_support (E : IsoClass K) (v : FinitePrime K) :
    v ∈ W.support E ↔ W.exponent E v ≠ 0 := Set.Finite.mem_toFinset _

def candidateIdeal (E : IsoClass K) : Ideal (𝓞 K) :=
  ∏ v ∈ W.support E, v.asIdeal ^ W.exponent E v

def candidateNorm (E : IsoClass K) : ℕ := (W.candidateIdeal E).absNorm

def family (negative : IsoClass K → Bool) : Family K :=
  selmerPointFamily W.candidateNorm negative

theorem candidateNorm_prod (E : IsoClass K) (S : Finset (FinitePrime K))
    (hs : W.support E ⊆ S) :
    (W.candidateNorm E : ℝ) = ∏ v ∈ S, primeNorm v ^ W.exponent E v := by
  simp only [candidateNorm, candidateIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow,
    primeNorm]
  apply Finset.prod_subset hs
  intro v _ hv
  simp only [mem_support, ne_eq, not_not] at hv
  rw [hv, pow_zero]

theorem candidateNorm_pos (E : IsoClass K) : 0 < W.candidateNorm E := by
  suffices 0 < (W.candidateNorm E : ℝ) by exact_mod_cast this
  rw [W.candidateNorm_prod E _ (Finset.Subset.refl _)]
  exact Finset.prod_pos fun v _ => pow_pos (zero_lt_one.trans_le (primeNorm_one_le v)) _

def localRatio (E : IsoClass K) (d : Kˣ) (v : FinitePrime K) : ℝ :=
  primeNorm v ^ ((W.exponent (twist (squareClass d) E) v : ℤ) - W.exponent E v)

/-- Works for any finite set containing all changes, including extra primes
where the quotient is one. -/
theorem norm_ratio_on (E : IsoClass K) (d : Kˣ) (S : Finset (FinitePrime K))
    (hs : ∀ v, v ∉ S → W.exponent (twist (squareClass d) E) v = W.exponent E v) :
    (W.candidateNorm (twist (squareClass d) E) : ℝ) =
      (W.candidateNorm E : ℝ) * ∏ v ∈ S, W.localRatio E d v := by
  let E' := twist (squareClass d) E
  let T := S ∪ (W.support E ∪ W.support E')
  have hp : ∏ v ∈ S, W.localRatio E d v = ∏ v ∈ T, W.localRatio E d v := by
    apply Finset.prod_subset Finset.subset_union_left
    intro v _ hv
    rw [localRatio, hs v hv, sub_self, zpow_zero]
  rw [hp, W.candidateNorm_prod E' T (Finset.subset_union_right.trans Finset.subset_union_right),
    W.candidateNorm_prod E T (Finset.subset_union_left.trans Finset.subset_union_right),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hq : 0 < primeNorm v := zero_lt_one.trans_le (primeNorm_one_le v)
  rw [localRatio, zpow_sub₀ hq.ne', zpow_natCast, zpow_natCast,
    mul_div_cancel₀ _ (pow_ne_zero _ hq.ne')]

def wildCost (E : IsoClass K) (d : Kˣ) : ℝ :=
  ∏ v ∈ wildPlaces K, W.localRatio E d v

def wildConstant : ℝ := ∏ v ∈ wildPlaces K, primeNorm v ^ W.bound v

theorem wildConstant_one_le : 1 ≤ W.wildConstant :=
  Finset.one_le_prod₀ fun v _ => one_le_pow₀ (primeNorm_one_le v)

theorem wildCost_lower (E : IsoClass K) (d : Kˣ) :
    W.wildConstant⁻¹ ≤ W.wildCost E d := by
  rw [wildConstant, ← Finset.prod_inv_distrib, wildCost]
  apply Finset.prod_le_prod₀
  · intro v _
    exact inv_nonneg.mpr (zero_le_one.trans (one_le_pow₀ (primeNorm_one_le v)))
  · intro v hv
    have hw := W.le_bound E v hv
    have hl : -(W.bound v : ℤ) ≤
        (W.exponent (twist (squareClass d) E) v : ℤ) - W.exponent E v := by
      rw [exponent, exponent, ite_eq_left ((mem_wildPlaces _).mp hv),
        ite_eq_left ((mem_wildPlaces _).mp hv)]
      omega
    simpa [zpow_neg, localRatio] using zpow_le_zpow_right₀ (primeNorm_one_le v) hl

theorem norm_ratio (E : IsoClass K) (d : Kˣ) :
    (W.candidateNorm (twist (squareClass d) E) : ℝ) =
      (W.candidateNorm E : ℝ) * (W.wildCost E d * ∏ v ∈ oddTame d, W.localRatio E d v) := by
  have hd : Disjoint (wildPlaces K) (oddTame d) :=
    Finset.disjoint_left.mpr fun v hv ht => ((mem_oddTame d v).mp ht).1 ((mem_wildPlaces v).mp hv)
  rw [wildCost, ← Finset.prod_union hd]
  apply W.norm_ratio_on
  intro v hv
  have hw : (6 : 𝓞 K) ∉ v.asIdeal :=
    fun h => hv (Finset.mem_union_left _ ((mem_wildPlaces v).mpr h))
  have he : (2 : ℤ) ∣ ordPrime K v d := by
    by_contra ho
    exact hv (Finset.mem_union_right _ ((mem_oddTame d v).mpr ⟨hw,ho⟩))
  simp only [exponent, ite_eq_right hw, tameFormula_even v d E he]

/-- Supplies all fields consumed by the large-prime argument. -/
def twistData (negative : IsoClass K → Bool) : TwistConductorData (W.family negative) where
  additive := tameAdditiveSet
  tameRamified := oddTame
  exponent := W.exponent
  wildCost := W.wildCost
  C := W.wildConstant
  C_one_le := W.wildConstant_one_le
  wild_lower := W.wildCost_lower
  ramified_of_odd := fun d v hv ho => (mem_oddTame d v).mpr ⟨hv,ho⟩
  ratio := W.norm_ratio
  tame_lower := by
    intro E d v hv
    obtain ⟨hw,ho⟩ := (mem_oddTame d v).mp hv
    simpa [hw, exponent] using
      tameFormula_odd v d E ho

theorem twist_mem_sample_iff (negative : IsoClass K → Bool)
    (h : FiniteCutoffs (W.family negative)) (E : IsoClass K) (d : Kˣ) {X : ℝ} (hX : 0 < X) :
    twist (squareClass d) E ∈ sample (W.family negative) h X ↔
      (W.candidateNorm E : ℝ) / X * twistCost (W.family negative) (W.twistData negative) E d < 1 := by
  rw [sample, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  change (W.candidateNorm (twist (squareClass d) E) : ℝ) < X ↔ _
  rw [W.norm_ratio, div_mul_eq_mul_div, div_lt_iff₀ hX, one_mul]
  rfl

theorem missing_twist_bound (negative : IsoClass K → Bool)
    (h : FiniteCutoffs (W.family negative)) (hfin : SquareSelmerFiniteness K)
    (Y : ℕ) (hY : 1 ≤ Y) {X : ℝ} (hX : 0 < X) (E : IsoClass K)
    (hE : E ∈ sample (W.family negative) h X) (hreg : regularClass E = true)
    (hbad : outsideSubgroupEvent (W.family negative) h (smallTwistGroup K hfin Y) X E) :
    (W.candidateNorm E : ℝ) / X < W.wildConstant * additiveProduct (tameAdditiveSet E) / Y :=
  outsideSubgroupEvent_imp_small_conductor (W.family negative) h (W.twistData negative)
    hfin Y hY hX E hE hreg hbad

end WildExponents
end SelmerRank
