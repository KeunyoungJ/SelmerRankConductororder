import SelmerRank.TwistArithmetic

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def primeNorm (v : FinitePrime K) : ℝ := v.asIdeal.absNorm

theorem primeNorm_one_le (v : FinitePrime K) : 1 ≤ primeNorm v := by
  have hn : 0 < v.asIdeal.absNorm := by
    rw [Ideal.absNorm_pos_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_ne_zero]
    exact v.ne_bot
  unfold primeNorm
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')

/-- The product of q_v² at the tame additive primes of the curve. -/
def additiveProduct (A : Finset (FinitePrime K)) : ℝ :=
  ∏ v ∈ A, primeNorm v ^ 2

theorem additiveProduct_one_le (A : Finset (FinitePrime K)) :
    1 ≤ additiveProduct A :=
  Finset.one_le_prod₀ fun v _ => one_le_pow₀ (primeNorm_one_le v)

theorem primeNorm_sq_le_additiveProduct {A : Finset (FinitePrime K)} {v : FinitePrime K}
    (hv : v ∈ A) : primeNorm v ^ 2 ≤ additiveProduct A := by
  apply (Finset.le_prod_max_one hv (fun w => primeNorm w ^ 2)).trans
  apply le_of_eq
  exact Finset.prod_congr rfl fun w _ => max_eq_left (one_le_pow₀ (primeNorm_one_le w))

/-- Product estimate used in H, lem:sup. T is the finite tame ramified
support, A the finite additive support, and w the combined wild cost.
At a tame additive prime the cost is at least q⁻², and at every other
tame ramified prime it is at least q. Only one large such prime is needed. -/
theorem large_nonadditive_cost
    (A T : Finset (FinitePrime K)) (c : FinitePrime K → ℝ)
    (C w : ℝ) (hC : 1 ≤ C) (hw : C⁻¹ ≤ w)
    (hlocal : ∀ v ∈ T, if v ∈ A then (primeNorm v ^ 2)⁻¹ ≤ c v
      else primeNorm v ≤ c v)
    {v : FinitePrime K} (hvT : v ∈ T) (hvA : v ∉ A) :
    primeNorm v ≤ C * additiveProduct A * (w * ∏ u ∈ T, c u) := by
  let f : FinitePrime K → ℝ := fun u => if u ∈ A then primeNorm u ^ 2 else 1
  have hf (u : FinitePrime K) : 1 ≤ f u := by
    simp only [f]
    split <;> simp [one_le_pow₀ (primeNorm_one_le u)]
  have hcl (u : FinitePrime K) (hu : u ∈ T) : 1 ≤ f u * c u := by
    have hh := hlocal u hu
    by_cases ha : u ∈ A
    · simp only [ha, ite_true] at hh
      have hpos : 0 < primeNorm u ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one (primeNorm_one_le u)) _
      have hm := mul_le_mul_of_nonneg_left hh hpos.le
      simpa [f,ha,hpos.ne'] using hm
    · simp only [ha, ite_false] at hh
      simpa [f,ha] using (primeNorm_one_le u).trans hh
  have hmain : primeNorm v ≤ ∏ u ∈ T, f u * c u := by
    have hv := hlocal v hvT
    simp only [hvA,ite_false] at hv
    have hsingle : f v * c v ≤ ∏ u ∈ T, f u * c u := by
      apply (Finset.le_prod_max_one hvT (fun u => f u * c u)).trans
      apply le_of_eq
      exact Finset.prod_congr rfl fun u hu => max_eq_left (hcl u hu)
    exact hv.trans (by simpa [f,hvA] using hsingle)
  have hA : (∏ u ∈ T, f u) ≤ additiveProduct A := by
    have heq : (∏ u ∈ T ∩ A, f u) = ∏ u ∈ T, f u := by
      apply Finset.prod_subset Finset.inter_subset_left
      intro u hu hnot
      have ha : u ∉ A := fun h => hnot (Finset.mem_inter.mpr ⟨hu,h⟩)
      simp [f,ha]
    rw [← heq]
    have hle := Finset.prod_le_prod_of_subset_of_one_le₀
      (f := f) (Finset.inter_subset_right : T ∩ A ⊆ A)
      (fun u _ => zero_le_one.trans (hf u)) (fun u _ _ => hf u)
    apply hle.trans
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro u hu
    simp [f,hu]
  have hcT : 0 ≤ ∏ u ∈ T, c u := by
    apply Finset.prod_nonneg
    intro u hu
    have hh := hlocal u hu
    split at hh
    · exact (by positivity : 0 ≤ (primeNorm u ^ 2)⁻¹).trans hh
    · exact (zero_le_one.trans (primeNorm_one_le u)).trans hh
  rw [Finset.prod_mul_distrib] at hmain
  have hh := hmain.trans (mul_le_mul_of_nonneg_right hA hcT)
  have hCw : 1 ≤ C*w := by
    have hc : 0 < C := zero_lt_one.trans_le hC
    simpa [hc.ne'] using mul_le_mul_of_nonneg_left hw hc.le
  have han : 0 ≤ additiveProduct A := zero_le_one.trans (additiveProduct_one_le A)
  calc
    primeNorm v ≤ additiveProduct A * (∏ u ∈ T, c u) := hh
    _ ≤ (C*w) * (additiveProduct A * ∏ u ∈ T, c u) := by
      simpa using mul_le_mul_of_nonneg_right hCw (mul_nonneg han hcT)
    _ = _ := by ring

variable (F : Family K) (h : FiniteCutoffs F)

/-- The local conductor data needed in H, lem:twist-cost and lem:sup.
The exponent function, reduction type and finite ramified support must
be constructed from the actual local elliptic curves. -/
structure TwistConductorData where
  additive : IsoClass K → Finset (FinitePrime K)
  tameRamified : Kˣ → Finset (FinitePrime K)
  exponent : IsoClass K → FinitePrime K → ℕ
  wildCost : IsoClass K → Kˣ → ℝ
  C : ℝ
  C_one_le : 1 ≤ C
  wild_lower : ∀ E d, C⁻¹ ≤ wildCost E d
  ramified_of_odd : ∀ (d : Kˣ) (v : FinitePrime K), (6 : 𝓞 K) ∉ v.asIdeal →
    ¬ (2 : ℤ) ∣ ordPrime K v d → v ∈ tameRamified d
  ratio : ∀ E d, (F.norm (twist (squareClass d) E) : ℝ) =
    (F.norm E : ℝ) * (wildCost E d *
      ∏ v ∈ tameRamified d,
        primeNorm v ^ ((exponent (twist (squareClass d) E) v : ℤ) - exponent E v))
  tame_lower : ∀ E d v, v ∈ tameRamified d →
    if v ∈ additive E then
      (-2 : ℤ) ≤ ((exponent (twist (squareClass d) E) v : ℤ) - exponent E v)
    else 1 ≤ ((exponent (twist (squareClass d) E) v : ℤ) - exponent E v)

def twistCost (D : TwistConductorData F) (E : IsoClass K) (d : Kˣ) : ℝ :=
  D.wildCost E d * ∏ v ∈ D.tameRamified d,
    primeNorm v ^ ((D.exponent (twist (squareClass d) E) v : ℤ) - D.exponent E v)

theorem large_prime_cost (D : TwistConductorData F) (E : IsoClass K) (d : Kˣ)
    (v : FinitePrime K) (hv : v ∈ D.tameRamified d) (ha : v ∉ D.additive E) :
    primeNorm v ≤ D.C * additiveProduct (D.additive E) * twistCost F D E d := by
  apply large_nonadditive_cost (D.additive E) (D.tameRamified d)
    (fun v => primeNorm v ^
      ((D.exponent (twist (squareClass d) E) v : ℤ) - D.exponent E v))
    D.C (D.wildCost E d) D.C_one_le (D.wild_lower E d) _ hv ha
  intro u hu
  have hl := D.tame_lower E d u hu
  by_cases hAu : u ∈ D.additive E
  · simp only [hAu,ite_true] at hl ⊢
    have hh := zpow_le_zpow_right₀ (primeNorm_one_le u) hl
    simpa [zpow_neg] using hh
  · simp only [hAu,ite_false] at hl ⊢
    simpa using zpow_le_zpow_right₀ (primeNorm_one_le u) hl

/-- H, lem:sup: the missing-twist event outside the two axes is contained
in the small-conductor event. The bound is valid for every fixed Y ≥ 1. -/
theorem outsideSubgroupEvent_imp_small_conductor
    (D : TwistConductorData F) (hfin : SquareSelmerFiniteness K)
    (Y : ℕ) (hY : 1 ≤ Y) {X : ℝ} (hX : 0 < X) (E : IsoClass K)
    (hE : E ∈ sample F h X) (hreg : regularClass E = true)
    (hbad : outsideSubgroupEvent F h (smallTwistGroup K hfin Y) X E) :
    (F.norm E : ℝ) / X < D.C * additiveProduct (D.additive E) / Y := by
  obtain ⟨d,hd,v,h6,hq,hodd⟩ :=
    missing_twist_large_prime K F h hfin Y X E hreg hbad
  have hY' : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hq' : (Y : ℝ) < primeNorm v := by
    unfold primeNorm
    exact_mod_cast hq
  have hT : (F.norm E : ℝ) / X < 1 := by
    apply (div_lt_iff₀ hX).mpr
    simpa [sample] using hE
  by_cases ha : v ∈ D.additive E
  · have hD := primeNorm_sq_le_additiveProduct ha
    have hq1 := primeNorm_one_le v
    have hq2 : primeNorm v ≤ primeNorm v ^ 2 := by nlinarith
    have hC := D.C_one_le
    have hDy : (Y : ℝ) < D.C * additiveProduct (D.additive E) := by
      exact hq'.trans_le (hq2.trans (hD.trans
        (le_mul_of_one_le_left (zero_le_one.trans (additiveProduct_one_le _)) hC)))
    exact hT.trans ((lt_div_iff₀ hY').mpr (by simpa using hDy))
  · have hc := large_prime_cost F D E d v (D.ramified_of_odd d v h6 hodd) ha
    have hN : (F.norm (twist (squareClass d) E) : ℝ) < X := by
      simpa [sample] using hd
    have hratio := D.ratio E d
    change (F.norm (twist (squareClass d) E) : ℝ) =
      (F.norm E : ℝ) * twistCost F D E d at hratio
    rw [hratio] at hN
    have hCpos : 0 < D.C * additiveProduct (D.additive E) :=
      mul_pos (zero_lt_one.trans_le D.C_one_le)
        (zero_lt_one.trans_le (additiveProduct_one_le _))
    have hN0 : 0 ≤ (F.norm E : ℝ) := by positivity
    apply (div_lt_div_iff₀ hX hY').mpr
    calc
      (F.norm E : ℝ) * Y ≤ (F.norm E : ℝ) * primeNorm v :=
        mul_le_mul_of_nonneg_left hq'.le hN0
      _ ≤ (F.norm E : ℝ) * (D.C * additiveProduct (D.additive E) * twistCost F D E d) :=
        mul_le_mul_of_nonneg_left hc hN0
      _ < (D.C * additiveProduct (D.additive E)) * X := by
        calc
          _ = (D.C * additiveProduct (D.additive E)) *
              ((F.norm E : ℝ) * twistCost F D E d) := by ring
          _ < _ := mul_lt_mul_of_pos_left hN hCpos

def smallConductorEvent (D : TwistConductorData F) (Y : ℕ)
    (X : ℝ) (E : IsoClass K) : Prop :=
  (F.norm E : ℝ) / X < D.C * additiveProduct (D.additive E) / Y

def missingTwistError (D : TwistConductorData F) (Y : ℕ) : ℝ → ℝ :=
  weightAverage F h (fun _ E => ind (regularClass E = false)) +
    weightAverage F h (fun X E => ind (smallConductorEvent F D Y X E))

theorem missingTwistError_bound (D : TwistConductorData F)
    (hfin : SquareSelmerFiniteness K) (Y : ℕ) (hY : 1 ≤ Y) {X : ℝ} (hX : 0 < X) :
    weightAverage F h (fun X E => ind (outsideSubgroupEvent F h (smallTwistGroup K hfin Y) X E)) X
      ≤ missingTwistError F h D Y X := by
  change mean (sample F h X) _ ≤ mean (sample F h X) _ + mean (sample F h X) _
  rw [← mean_add]
  apply mean_mono
  intro E hE
  by_cases hbad : outsideSubgroupEvent F h (smallTwistGroup K hfin Y) X E
  · by_cases hreg : regularClass E = false
    · simp only [ind,hbad,hreg,ite_true]
      exact le_add_of_nonneg_right (by positivity)
    · have he := outsideSubgroupEvent_imp_small_conductor F h D hfin Y hY hX E hE
        (Bool.eq_true_of_not_eq_false hreg) hbad
      have hsmall : smallConductorEvent F D Y X E := he
      simp [ind,hbad,hreg,hsmall]
  · simp only [ind,hbad,ite_false]
    exact add_nonneg (by positivity) (by positivity)

end SelmerRank
