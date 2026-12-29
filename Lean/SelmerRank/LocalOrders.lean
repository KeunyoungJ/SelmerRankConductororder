import SelmerRank.TwistCost

/-!
Finite-prime orders for the short-equation quotient. The integer
minimum below omits zero coordinates. Its Euclidean remainder is the minimum
after primitive scaling. The identification of the tame formula with the
geometric conductor is a separate obligation.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem ordPrime_eq_count (v : FinitePrime K) (x : Kˣ) :
    ordPrime K v x =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) := by
  let a := IsLocalization.sec (𝓞 K)⁰ (x : K)
  have ha : algebraMap (𝓞 K) K (a.2 : 𝓞 K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero a.2.property)
  have he : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (a.2 : 𝓞 K))⁻¹ *
        ↑(Ideal.span {a.1}) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, ← map_mul, mul_comm, ← div_eq_mul_inv]
    exact congrArg _ ((eq_div_iff ha).mpr (IsLocalization.sec_spec (𝓞 K)⁰ (x : K)))
  rw [FractionalIdeal.count_well_defined K v
    (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact x.ne_zero) he]
  change -(-(_ : ℤ) - -(_ : ℤ)) = _
  ring

theorem ordPrime_cofinite (x : Kˣ) :
    ∀ᶠ v : FinitePrime K in cofinite, ordPrime K v x = 0 := by
  simp_rw [ordPrime_eq_count]
  exact FractionalIdeal.finite_factors _

theorem ordPrime_mul (v : FinitePrime K) (x y : Kˣ) :
    ordPrime K v (x*y) = ordPrime K v x + ordPrime K v y := by
  simp [ordPrime, map_mul, add_comm]

theorem ordPrime_pow (v : FinitePrime K) (x : Kˣ) (n : ℕ) :
    ordPrime K v (x^n) = n * ordPrime K v x := by
  rw [ordPrime, map_pow, Int.toAdd_pow, ordPrime]
  ring

/-- Auxiliary totalization. Only nonzero factors use this order in the minimum. -/
def coeffOrder (v : FinitePrime K) (x : K) : ℤ :=
  if hx : x = 0 then 0 else ordPrime K v (Units.mk0 x hx)

theorem coeffOrder_cofinite (x : K) :
    ∀ᶠ v : FinitePrime K in cofinite, coeffOrder v x = 0 := by
  by_cases hx : x = 0
  · simp [coeffOrder, hx]
  · simpa only [coeffOrder, dite_eq_right hx] using ordPrime_cofinite (Units.mk0 x hx)

theorem coeffOrder_scale (v : FinitePrime K) (d : Kˣ) (n : ℕ) {x : K} (hx : x ≠ 0) :
    coeffOrder v ((d : K)^n*x) = n * ordPrime K v d + coeffOrder v x := by
  have h := mul_ne_zero (pow_ne_zero n d.ne_zero) hx
  have he : Units.mk0 ((d : K)^n*x) h = d^n * Units.mk0 x hx := by
    ext
    simp
  rw [coeffOrder, dite_eq_right h, he, ordPrime_mul, ordPrime_pow, coeffOrder, dite_eq_right hx]

def weightedOrder (v : FinitePrime K) (p : Pair K) : ℤ :=
  if p.val.1 = 0 then 2 * coeffOrder v p.val.2
  else if p.val.2 = 0 then 3 * coeffOrder v p.val.1
  else min (3 * coeffOrder v p.val.1) (2 * coeffOrder v p.val.2)

def contentOrder (v : FinitePrime K) (p : Pair K) : ℤ := weightedOrder v p / 12

theorem contentOrder_regular (v : FinitePrime K) (p : Pair K)
    (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0) :
    contentOrder v p = min (coeffOrder v p.val.1 / 4) (coeffOrder v p.val.2 / 6) := by
  simp only [contentOrder, weightedOrder, ite_eq_right ha, ite_eq_right hb]
  omega

theorem weightedOrder_twistPair (v : FinitePrime K) (d : Kˣ) (p : Pair K) :
    weightedOrder v (twistPair d p) = weightedOrder v p + 6 * ordPrime K v d := by
  simp only [weightedOrder, twistPair, mul_eq_zero, pow_ne_zero _ d.ne_zero, false_or]
  by_cases ha : p.val.1 = 0
  · have hb : p.val.2 ≠ 0 := by
      intro hb
      have := p.property
      simp [ha, hb] at this
    rw [ite_eq_left ha, ite_eq_left ha, coeffOrder_scale v d 3 hb]
    norm_num
    ring
  · rw [ite_eq_right ha, ite_eq_right ha, coeffOrder_scale v d 2 ha]
    by_cases hb : p.val.2 = 0
    · rw [ite_eq_left hb, ite_eq_left hb]
      norm_num
      ring
    · rw [ite_eq_right hb, ite_eq_right hb, coeffOrder_scale v d 3 hb]
      norm_num
      omega

theorem discOrder_twistPair (v : FinitePrime K) (d : Kˣ) (p : Pair K) :
    ordPrime K v (shortCurve (twistPair d p)).Δ' =
      ordPrime K v (shortCurve p).Δ' + 6 * ordPrime K v d := by
  have he : (shortCurve (twistPair d p)).Δ' = (shortCurve p).Δ' * d^6 := by
    apply Units.ext
    change (shortCurve (twistPair d p)).Δ = (shortCurve p).Δ * ((d^6 : Kˣ) : K)
    rw [shortCurve_discriminant, shortCurve_discriminant, Units.val_pow_eq_pow_val]
    simp only [twistPair]
    ring
  rw [he, ordPrime_mul, ordPrime_pow]
  norm_num

omit [NumberField K] in
theorem scale_eq_twistPair {p q : Pair K} (h : (scale K 2).r p q) :
    ∃ u : Kˣ, q = twistPair (u^2) p := by
  obtain ⟨u,h₁,h₂⟩ := h
  refine ⟨u, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
    simp only [twistPair, Units.val_pow_eq_pow_val, ← pow_mul, h₁, h₂]

theorem contentOrder_twistPair_sq (v : FinitePrime K) (u : Kˣ) (p : Pair K) :
    contentOrder v (twistPair (u^2) p) = contentOrder v p + ordPrime K v u := by
  simp only [contentOrder, weightedOrder_twistPair, ordPrime_pow]
  norm_num
  omega

/-- Primitive minimum and discriminant order, including j = 0 and 1728. -/
def primitiveMin (v : FinitePrime K) : IsoClass K → ℤ :=
  Quotient.lift (fun p => weightedOrder v p % 12) (by
    intro p q h
    obtain ⟨u, rfl⟩ := scale_eq_twistPair h
    rw [weightedOrder_twistPair, ordPrime_pow]
    norm_num
    omega)

def primitiveDisc (v : FinitePrime K) : IsoClass K → ℤ :=
  Quotient.lift (fun p => ordPrime K v (shortCurve p).Δ' - 12 * contentOrder v p) (by
    intro p q h
    obtain ⟨u, rfl⟩ := scale_eq_twistPair h
    rw [discOrder_twistPair, contentOrder_twistPair_sq, ordPrime_pow]
    norm_num
    ring)

theorem primitiveMin_twist (v : FinitePrime K) (d : Kˣ) (E : IsoClass K) :
    primitiveMin v (twist (squareClass d) E) =
      (primitiveMin v E + 6 * ordPrime K v d) % 12 := by
  induction E using Quotient.inductionOn with
  | _ p =>
    change weightedOrder v (twistPair d p) % 12 = (weightedOrder v p % 12 + _) % 12
    rw [weightedOrder_twistPair]
    omega

theorem primitiveDisc_twist (v : FinitePrime K) (d : Kˣ) (E : IsoClass K) :
    primitiveDisc v (twist (squareClass d) E) - primitiveMin v (twist (squareClass d) E) =
      primitiveDisc v E - primitiveMin v E := by
  induction E using Quotient.inductionOn with
  | _ p =>
    change ordPrime K v (shortCurve (twistPair d p)).Δ' - 12 * contentOrder v (twistPair d p) -
      weightedOrder v (twistPair d p) % 12 = ordPrime K v (shortCurve p).Δ' -
        12 * contentOrder v p - weightedOrder v p % 12
    simp only [contentOrder, discOrder_twistPair, weightedOrder_twistPair]
    omega

theorem primitiveOrders_cofinite (E : IsoClass K) :
    ∀ᶠ v : FinitePrime K in cofinite, primitiveMin v E = 0 ∧ primitiveDisc v E = 0 := by
  induction E using Quotient.inductionOn with
  | _ p =>
    filter_upwards [coeffOrder_cofinite p.val.1, coeffOrder_cofinite p.val.2,
      ordPrime_cofinite (shortCurve p).Δ'] with v ha hb hd
    change weightedOrder v p % 12 = 0 ∧
      ordPrime K v (shortCurve p).Δ' - 12 * contentOrder v p = 0
    simp [contentOrder, weightedOrder, ha, hb, hd]

/-- The valuation rule at places of residue characteristic greater than three. -/
def tameFormula (v : FinitePrime K) (E : IsoClass K) : ℕ :=
  if primitiveMin v E = 0 then (if primitiveDisc v E = 0 then 0 else 1) else 2

theorem tameFormula_even (v : FinitePrime K) (d : Kˣ) (E : IsoClass K)
    (he : (2 : ℤ) ∣ ordPrime K v d) :
    tameFormula v (twist (squareClass d) E) = tameFormula v E := by
  have hm : primitiveMin v (twist (squareClass d) E) = primitiveMin v E := by
    induction E using Quotient.inductionOn with
    | _ p =>
      change weightedOrder v (twistPair d p) % 12 = weightedOrder v p % 12
      rw [weightedOrder_twistPair]
      omega
  have hl := primitiveDisc_twist v d E
  unfold tameFormula
  rw [hm, show primitiveDisc v (twist (squareClass d) E) = primitiveDisc v E by omega]

theorem tameFormula_odd (v : FinitePrime K) (d : Kˣ) (E : IsoClass K)
    (ho : ¬ (2 : ℤ) ∣ ordPrime K v d) :
    if primitiveMin v E ≠ 0 then
      (-2 : ℤ) ≤ (tameFormula v (twist (squareClass d) E) : ℤ) - tameFormula v E
    else 1 ≤ (tameFormula v (twist (squareClass d) E) : ℤ) - tameFormula v E := by
  unfold tameFormula
  rw [primitiveMin_twist]
  split_ifs <;> omega

end SelmerRank
