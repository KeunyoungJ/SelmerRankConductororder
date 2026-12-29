import SelmerRank.CubicNormField

/-! Descent of fixed divisors and leading residues in a cyclic cubic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter
open scoped Classical NumberField nonZeroDivisors Pointwise

namespace SelmerRank.CubicDivisor
open CubicTameNorm CubicNormIndex
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (hd : Module.finrank K L = 3)
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)

local notation "S" => ramified K L
local notation "t" => action S hd (ramified_three hd) σ
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap K L))
local instance (priority := high) fixedDivisorGroup {F : Type} [Field F] [NumberField F]
    (R : Finset (FinitePrime F)) : Group (divisor R) := (inferInstance : CommGroup (divisor R)).toGroup

def baseSet (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] := (ramified K L).image (underPrime K)

local notation "R" => baseSet K L

def basePlace (w : S) : R :=
  ⟨underPrime K w.val,Finset.mem_image_of_mem _ w.property⟩

theorem same_ramification (u w : FinitePrime L) (h : underPrime K u = underPrime K w) :
    u.asIdeal.ramificationIdx (𝓞 K) = w.asIdeal.ramificationIdx (𝓞 K) := by
  let : u.asIdeal.LiesOver (underPrime K w).asIdeal := h ▸ inferInstanceAs
    (u.asIdeal.LiesOver (underPrime K u).asIdeal)
  exact Ideal.ramificationIdx_eq_of_isGaloisGroup (underPrime K w).asIdeal u.asIdeal w.asIdeal
    (L ≃ₐ[K] L)

theorem ramified_iff (w : FinitePrime L) : underPrime K w ∈ R ↔ w ∈ S := by
  refine ⟨?_,fun h => Finset.mem_image_of_mem _ h⟩
  intro hw
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hw
  rw [mem_ramified] at hu ⊢
  exact (same_ramification u w he) ▸ hu

omit [IsGalois K L] in
theorem base_order (w : FinitePrime L) (x : Kˣ) :
    ordPrime L w (ι x) = (w.asIdeal.ramificationIdx (𝓞 K) : ℤ) * ordPrime K (underPrime K w) x := by
  have h := valuation_liesOver L (underPrime K w) w (x:K)
  change (underPrime K w).valuation K x ^ w.asIdeal.ramificationIdx (𝓞 K) =
    w.valuation L (ι x) at h
  rw [valuation_eq_exp_coeffOrder _ x.ne_zero,valuation_eq_exp_coeffOrder _ (ι x).ne_zero,
    coeffOrder_unit,coeffOrder_unit,← WithZero.exp_nsmul,WithZero.exp_injective.eq_iff,
    Int.nsmul_eq_mul] at h
  rw [mul_neg,neg_inj] at h
  exact h.symm

def baseFactor (w : S) : Factor (basePlace w).val →* Factor w.val :=
  mapFactor w.val (underPrime K w.val) (base_principal _ _ (ramified_three hd w))

include hd in
theorem baseFactor_ord (w : S) (x : Factor (basePlace w).val) :
    ordFactor w.val (baseFactor hd w x) = 3 * ordFactor (basePlace w).val x := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  change ordPrime L w.val (ι a) = 3 * ordPrime K (underPrime K w.val) a
  rw [base_order,ramified_three hd w]
  rfl

def baseExponent (x : divisor R) (w : FinitePrime L) : ℤ :=
  (w.asIdeal.ramificationIdx (𝓞 K) : ℤ) * exponent R x (underPrime K w)

omit [IsGalois K L] in
theorem baseExponent_cofinite (x : divisor R) : ∀ᶠ w in cofinite, baseExponent x w = 0 := by
  filter_upwards [(cofinite_under (K:=K) (L:=L)).eventually (exponent_cofinite R x)] with w hw
  rw [baseExponent,hw,mul_zero]

def extendDivisor : divisor R →* divisor S where
  toFun x := assemble S (baseExponent x) (baseExponent_cofinite x)
    (fun w => baseFactor hd w (component R (basePlace w) x)) (fun w => by
      rw [baseExponent,ramified_three hd w,baseFactor_ord,← exponent_component]
      rfl)
  map_one' := by
    apply divisor_ext S
    · intro w
      simp [baseExponent]
    · intro w
      simp
  map_mul' x y := by
    apply divisor_ext S
    · intro w
      simp [baseExponent,exponent_mul,mul_add]
    · intro w
      simp

@[simp] theorem exponent_extend (x : divisor R) (w : FinitePrime L) :
    exponent S (extendDivisor hd x) w = baseExponent x w :=
  by rw [extendDivisor, MonoidHom.coe_mk, OneHom.coe_mk, exponent_assemble]

@[simp] theorem component_extend (x : divisor R) (w : S) :
    component S w (extendDivisor hd x) = baseFactor hd w (component R (basePlace w) x) := rfl

theorem extend_diagonal (x : Kˣ) :
    extendDivisor hd (diagonal R x) = diagonal S (ι x) := by
  apply divisor_ext S
  · intro w
    rw [exponent_extend,baseExponent,exponent_diagonal,exponent_diagonal,base_order]
  · intro w
    rfl

theorem extend_fixed (x : divisor R) : t (extendDivisor hd x) = extendDivisor hd x := by
  apply divisor_ext S
  · intro w
    rw [exponent_action,exponent_extend,exponent_extend,baseExponent,baseExponent,
      same_ramification (τ w) w (transported_under σ w), transported_under]
  · intro w
    rw [component_action,component_extend]
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective _ (component R (basePlace w) x)
    rw [← ha]
    change cls w.val (onUnits σ (ι a)) = cls w.val (ι a)
    exact congrArg (cls w.val) (Units.ext (σ.commutes (a:K)))

include hd hσ in
theorem fiber_transitive (w u : FinitePrime L) (h : underPrime K u = underPrime K w) :
    u = w ∨ u = τ w ∨ u = τ (τ w) := by
  let : u.asIdeal.LiesOver (underPrime K w).asIdeal :=
    h ▸ inferInstanceAs (u.asIdeal.LiesOver (underPrime K u).asIdeal)
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (underPrime K w).asIdeal
    u.asIdeal w.asIdeal (L ≃ₐ[K] L)
  have he : transportedFinitePrime g.toRingEquiv w = u := by
    apply HeightOneSpectrum.ext
    change w.asIdeal.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom = _
    rw [← hg]
    ext x
    exact Ideal.smul_mem_pointwise_smul_iff
  have hgen : Subgroup.zpowers σ = ⊤ := by
    have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,orderOf_eq_prime (sigma_three hd σ) hσ,
      IsGalois.card_aut_eq_finrank,hd]
  have hg' : g ∈ Subgroup.zpowers σ := by rw [hgen]; trivial
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg'
  have hn : σ ^ n = σ ^ (n % 3) := by
    conv => lhs; rw [show n = n % 3 + 3 * (n / 3) by omega,zpow_add,zpow_mul,zpow_ofNat, sigma_three hd σ, one_zpow,mul_one]
  rw [hn] at he
  have hn' : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn' with hn'|hn'|hn'
  · rw [hn',zpow_zero] at he
    left
    rw [← he]
    apply valuation_injective L
    ext x
    rw [transportedFinitePrime_valuation]
    rfl
  · rw [hn',zpow_one] at he
    exact Or.inr (Or.inl he.symm)
  · rw [hn',zpow_ofNat,pow_two] at he
    right
    right
    rw [← he]
    apply valuation_injective L
    ext x
    rw [transportedFinitePrime_valuation,transportedFinitePrime_valuation,transportedFinitePrime_valuation]
    rfl

include hd hσ in
theorem fixed_exponent (x : divisor S) (hx : t x = x) (w u : FinitePrime L)
    (h : underPrime K u = underPrime K w) : exponent S x u = exponent S x w := by
  have he (z : FinitePrime L) : exponent S x (τ z) = exponent S x z := by
    rw [← exponent_action S hd (ramified_three hd) σ, hx]
  rcases fiber_transitive hd σ hσ w u h with rfl|rfl|rfl
  · rfl
  · exact he w
  · exact (he _).trans (he w)

omit [IsGalois K L] in
theorem over_exists (v : FinitePrime K) : ∃ w : FinitePrime L, underPrime K w = v := by
  have h := sum_ramification_inertia_primes (K:=L) v
  have hp : (primesAbove (K:=L) v).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at h
    exact Module.finrank_pos.ne' h.symm
  obtain ⟨w,hw⟩ := hp
  exact ⟨w,(mem_primesAbove v w).mp hw⟩

include hd in
theorem ramified_unique (w u : S) (h : basePlace u = basePlace w) : u = w := by
  have hc : underPrime K u.val = underPrime K w.val := congrArg Subtype.val h
  let : u.val.asIdeal.LiesOver (underPrime K w.val).asIdeal :=
    hc ▸ inferInstanceAs (u.val.asIdeal.LiesOver (underPrime K u.val).asIdeal)
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (underPrime K w.val).asIdeal
    u.val.asIdeal w.val.asIdeal (L ≃ₐ[K] L)
  apply Subtype.ext
  have hf := transported_fixed S hd (ramified_three hd) g w
  have he' : transportedFinitePrime g.toRingEquiv w.val = u.val := by
    apply HeightOneSpectrum.ext
    change w.val.asIdeal.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom = _
    rw [← hg]
    ext x
    exact Ideal.smul_mem_pointwise_smul_iff
  exact he'.symm.trans hf

include hd hσ in
theorem fixed_lift (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal →
    w.asIdeal.ramificationIdx (𝓞 K) = 1) (x : divisor S) (hx : t x = x) :
    ∃ y : divisor R, extendDivisor hd y = x := by
  choose p hp using fun v : FinitePrime K => over_exists (L:=L) v
  let q : R → S := fun v => ⟨p v.val,(ramified_iff (p v.val)).mp ((hp v.val).symm ▸ v.property)⟩
  have hq (v : R) : basePlace (q v) = v := Subtype.ext (hp v.val)
  have hq' (w : S) : q (basePlace w) = w := ramified_unique hd w _ (hq _)
  have hl (w : S) : ∃ a : Factor (basePlace w).val,
      baseFactor hd w a = component S w x := by
    have hn : (3 : 𝓞 L) ∉ w.val.asIdeal :=
      fun h => (mem_ramified w.val).mp w.property (ht _ h)
    have he : localAction S hd (ramified_three hd) σ w (component S w x) = component S w x := by
      rw [← component_action S hd (ramified_three hd) σ, hx]
    exact (fixed_range w.val (underPrime K w.val) hd (ramified_three hd w) σ hσ hn _).mp he
  choose a ha using hl
  let f := fun v : FinitePrime K => exponent S x (p v) /
    (p v).asIdeal.ramificationIdx (𝓞 K)
  have hf : ∀ᶠ v in cofinite, f v = 0 := by
    have hi : Function.Injective p := Function.LeftInverse.injective hp
    filter_upwards [hi.tendsto_cofinite.eventually (exponent_cofinite S x)] with v hv
    rw [show f v = exponent S x (p v) / _ from rfl,hv,Int.zero_ediv]
  have hlocal (v : R) : f v.val = ordFactor (basePlace (q v)).val (a (q v)) := by
    have he := congrArg (ordFactor (q v).val) (ha (q v))
    rw [baseFactor_ord,← exponent_component] at he
    change exponent S x (q v).val / ((q v).val.asIdeal.ramificationIdx (𝓞 K) : ℤ) = _
    rw [ramified_three hd (q v),← he]
    omega
  have hc : ∃ b : ∀ v : R, Factor v.val, ∀ w : S, b (basePlace w) = a w := by
    refine ⟨fun v => hq v ▸ a (q v),?_⟩
    intro w
    have he (u : S) (hu : u = w) (e : basePlace u = basePlace w) :
        (e ▸ a u : Factor (basePlace w).val) = a w := by
      subst u
      rfl
    exact he _ (hq' w) (hq _)
  obtain ⟨b,hb⟩ := hc
  have hb' (v : R) : f v.val = ordFactor v.val (b v) := by
    rw [← hq v,hb]
    exact (congrArg (fun u : R => f u.val) (hq v)).trans (hlocal v)
  refine ⟨assemble R f hf b hb',?_⟩
  apply divisor_ext S
  · intro w
    rw [exponent_extend,baseExponent,exponent_assemble]
    by_cases hw : w ∈ S
    · let u : S := ⟨w,hw⟩
      change (u.val.asIdeal.ramificationIdx (𝓞 K) : ℤ) * f (basePlace u).val = exponent S x u.val
      rw [ramified_three hd u,hb',hb]
      exact (baseFactor_ord hd u (a u)).symm.trans
        ((congrArg _ (ha u)).trans (exponent_component S x u).symm)
    · have hi := (mem_ramified w).not.mp hw
      have hj := (same_ramification (p (underPrime K w)) w (hp _)).trans (not_not.mp hi)
      rw [not_not.mp hi]
      unfold f
      rw [hj,Int.ofNat_one,one_mul,Int.ediv_one]
      exact fixed_exponent hd σ hσ x hx w _ (hp _)
  · intro w
    rw [component_extend,component_assemble,hb,ha]

theorem outside_ramification (w : FinitePrime L) (h : underPrime K w ∉ R) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
  not_not.mp ((mem_ramified w).not.mp ((ramified_iff w).not.mp h))

include hd hσ in
theorem split_cycle (v : FinitePrime K) (h : (primesAbove (K:=L) v).card = 3)
    (w : FinitePrime L) (hw : underPrime K w = v) :
    w ≠ τ w ∧ w ≠ τ (τ w) ∧ τ w ≠ τ (τ w) := by
  have hp : primesAbove (K:=L) v ⊆ {w,τ w,τ (τ w)} := by
    intro u hu
    have he := (mem_primesAbove v u).mp hu
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      fiber_transitive hd σ hσ w u (he.trans hw.symm)
  have hc := Finset.card_le_card hp
  rw [h] at hc
  have hb : w ≠ τ w := by
    intro he
    rw [← he,← he] at hc
    simp at hc
  have ha : τ w ≠ τ (τ w) := fun he => hb (transported_injective hd σ he)
  refine ⟨hb,?_,ha⟩
  intro he
  rw [← he,Finset.insert_eq_of_mem (by simp : w ∈ ({τ w,w} : Finset _)),
    Finset.card_insert_of_notMem (by simp [hb.symm]), Finset.card_singleton] at hc
  omega

theorem primeDivisor (T : Finset (FinitePrime L)) (w : FinitePrime L) (hw : w ∉ T) :
    ∃ y : divisor T, (∀ u, exponent T y u = if u = w then 1 else 0) ∧
      ∀ u : T, component T u y = 1 := by
  let f := fun u : FinitePrime L => if u = w then (1:ℤ) else 0
  have hf : ∀ᶠ u in cofinite, f u = 0 := by
    filter_upwards [({w} : Finset (FinitePrime L)).eventually_cofinite_notMem] with u hu
    exact ite_eq_right (by simpa using hu)
  have ha (u : T) : f u.val = ordFactor u.val 1 := by
    rw [ordFactor_one]
    unfold f
    rw [ite_eq_right (show u.val ≠ w from fun h => hw (h ▸ u.property))]
  exact ⟨assemble T f hf (fun _ => 1) ha,fun _ => exponent_assemble _ _ _ _ _ _,fun _ => rfl⟩

include hd hσ in
theorem split_norm (v : FinitePrime K) (hv : v ∉ R) (h : (primesAbove (K:=L) v).card = 3)
    (x : divisor R) (hx : ∀ u, exponent R x u = if u = v then 1 else 0)
    (hx' : ∀ u : R, component R u x = 1) :
    extendDivisor hd x ∈ (cyclicNorm (A:=divisor S) t).range := by
  obtain ⟨w,hw⟩ := over_exists (L:=L) v
  obtain ⟨y,hy,hy'⟩ := primeDivisor S w ((ramified_iff w).not.mp (by rwa [hw]))
  refine ⟨y,?_⟩
  apply divisor_ext S
  · intro u
    rw [exponent_norm,hy,hy,hy,exponent_extend,baseExponent,hx]
    by_cases he : underPrime K u = v
    · have hu := split_cycle hd σ hσ v h u he
      have e := outside_ramification u (he.symm ▸ hv)
      rw [ite_eq_left he,e,Int.ofNat_one,one_mul]
      rcases fiber_transitive hd σ hσ u w (hw.trans he.symm) with h₁|h₁|h₁
      · simp [h₁,hu.1.symm,hu.2.1.symm]
      · simp [h₁,hu.1,hu.2.2.symm]
      · simp [h₁,hu.2.1,hu.2.2]
    · have h₁ : u ≠ w := fun e => he (e ▸ hw)
      have h₂ : τ u ≠ w := fun e => he ((transported_under σ u).symm.trans (e ▸ hw))
      have h₃ : τ (τ u) ≠ w := fun e => he ((transported_under σ u).symm.trans
        ((transported_under σ _).symm.trans (e ▸ hw)))
      simp [he,h₁,h₂,h₃]
  · intro u
    rw [component_norm,hy',map_one,component_extend,hx',map_one]

def fixedSubgroup := (cyclicDiff (A:=divisor S) t).ker

def denominators : Subgroup (divisor S) :=
  ((diagonal S).comp ι).range ⊔ (cyclicNorm (A:=divisor S) t).range

abbrev NormQuotient := fixedSubgroup hd σ ⧸ (denominators hd σ).subgroupOf (fixedSubgroup hd σ)

theorem fixed_mem (x : divisor S) : x ∈ fixedSubgroup hd σ ↔ t x = x :=
  div_eq_one

theorem denominators_fixed : denominators hd σ ≤ fixedSubgroup hd σ := by
  apply sup_le _ (norm_fixed _ (action_three S hd (ramified_three hd) σ))
  rintro _ ⟨x,rfl⟩
  rw [MonoidHom.comp_apply,← extend_diagonal hd]
  exact (fixed_mem hd σ _).mpr (extend_fixed hd σ _)

def label : divisor R →* NormQuotient hd σ :=
  (QuotientGroup.mk' _).comp ((extendDivisor hd).codRestrict (fixedSubgroup hd σ)
    (fun x => (fixed_mem hd σ _).mpr (extend_fixed hd σ x)))

theorem label_one_iff (x : divisor R) : label hd σ x = 1 ↔
    extendDivisor hd x ∈ denominators hd σ :=
  QuotientGroup.eq_one_iff _

theorem label_diagonal (x : Kˣ) : label hd σ (diagonal R x) = 1 := by
  rw [label_one_iff,extend_diagonal]
  exact (le_sup_left : ((diagonal S).comp ι).range ≤ denominators hd σ) ⟨x,rfl⟩

include hσ in
theorem label_split (v : FinitePrime K) (hv : v ∉ R) (h : (primesAbove (K:=L) v).card = 3)
    (x : divisor R) (hx : ∀ u, exponent R x u = if u = v then 1 else 0)
    (hx' : ∀ u : R, component R u x = 1) : label hd σ x = 1 := by
  rw [label_one_iff]
  exact (le_sup_right : (cyclicNorm (A:=divisor S) t).range ≤ denominators hd σ)
    (split_norm hd σ hσ v hv h x hx hx')

theorem quotient_cube (x : NormQuotient hd σ) : x^3 = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff (a^3)).mpr
  change a.val^3 ∈ denominators hd σ
  apply (le_sup_right : (cyclicNorm (A:=divisor S) t).range ≤ denominators hd σ)
  refine ⟨a.val,?_⟩
  have h := (fixed_mem hd σ _).mp a.property
  change a.val * t a.val * t (t a.val) = _
  rw [h,h,pow_succ,pow_two]

include hσ in
theorem label_surjective (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal →
    w.asIdeal.ramificationIdx (𝓞 K) = 1) : Function.Surjective (label hd σ) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ z
  obtain ⟨y,hy⟩ := fixed_lift hd σ hσ ht x.val ((fixed_mem hd σ _).mp x.property)
  exact ⟨y,congrArg (QuotientGroup.mk' _) (Subtype.ext hy)⟩

theorem quotient_card :
    Nat.card (NormQuotient hd σ) = baseNormIndex (D:=divisor S) (diagonal S) t K := rfl

include hσ in
theorem quotient_finite (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal →
    w.asIdeal.ramificationIdx (𝓞 K) = 1) : Finite (NormQuotient hd σ) := by
  have h : (diagonal R).range ≤ (label hd σ).ker := by
    rintro _ ⟨x,rfl⟩
    exact label_diagonal hd σ x
  have hi := diagonal_finite R
  have h' : (label hd σ).ker.index ≠ 0 := by
    intro e
    exact hi (by rw [← Subgroup.relIndex_mul_index h,e,mul_zero])
  have he := QuotientGroup.quotientKerEquivOfSurjective (label hd σ) (label_surjective hd σ hσ ht)
  let : Finite (divisor R ⧸ (label hd σ).ker) := Nat.finite_of_card_ne_zero h'
  exact Finite.of_equiv _ he.toEquiv

end SelmerRank.CubicDivisor
