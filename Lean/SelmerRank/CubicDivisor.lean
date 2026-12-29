import SelmerRank.CubicNormIndex
import SelmerRank.IntegralPair
import SelmerRank.ContactExtension

/-! Divisors with the first nonzero residue at the selected tame primes. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank.CubicDivisor
open CubicTameNorm CubicNormIndex

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (R : Finset (FinitePrime L))

theorem ord_eq_of_value_eq (w : FinitePrime L) (x y : Lˣ)
    (h : w.valuation L x = w.valuation L y) : ordPrime L w x = ordPrime L w y := by
  rw [valuation_eq_exp_coeffOrder w x.ne_zero,valuation_eq_exp_coeffOrder w y.ne_zero,
    coeffOrder_unit,coeffOrder_unit,WithZero.exp_injective.eq_iff,neg_inj] at h
  exact h

def ordFactor (w : FinitePrime L) : Factor w → ℤ :=
  Quotient.lift (ordPrime L w) (fun x y h =>
    ord_eq_of_value_eq w x y (value_of_cls_eq w (Quotient.sound h)))

@[simp] theorem ordFactor_cls (w : FinitePrime L) (x : Lˣ) :
    ordFactor w (cls w x) = ordPrime L w x := rfl

@[simp] theorem ordFactor_one (w : FinitePrime L) : ordFactor w 1 = 0 := by
  rw [← map_one (cls w),ordFactor_cls]
  simp [ordPrime]

theorem ordFactor_mul (w : FinitePrime L) (x y : Factor w) :
    ordFactor w (x * y) = ordFactor w x + ordFactor w y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ y
  rw [← map_mul]
  exact ordPrime_mul w a b

theorem ordFactor_inv (w : FinitePrime L) (x : Factor w) :
    ordFactor w x⁻¹ = -ordFactor w x := by
  have h := ordFactor_mul w x x⁻¹
  rw [mul_inv_cancel,ordFactor_one] at h
  omega

/-- At each selected prime the valuation of the local factor agrees with
the exponent of the fractional ideal. At the other primes only the
fractional ideal contributes. -/
def divisor : Subgroup ((NFFractionalIdeal L)ˣ × (∀ w : R, Factor w.val)) where
  carrier := {x | ∀ w : R, FractionalIdeal.count L w.val x.1.val = ordFactor w.val (x.2 w)}
  one_mem' := by
    intro w
    exact (FractionalIdeal.count_one L w.val).trans (ordFactor_one w.val).symm
  mul_mem' {x y} hx hy := by
    intro w
    change FractionalIdeal.count L w.val (x.1.val * y.1.val) = ordFactor w.val (x.2 w * y.2 w)
    rw [FractionalIdeal.count_mul _ _ x.1.ne_zero y.1.ne_zero,hx w,hy w,ordFactor_mul]
  inv_mem' {x} hx := by
    intro w
    change FractionalIdeal.count L w.val (x.1⁻¹).val = ordFactor w.val (x.2 w)⁻¹
    rw [Units.val_inv_eq_inv_val,FractionalIdeal.count_inv,hx w,ordFactor_inv]

/-- Use the same projection of the commutative group structure as
the relative-index identities for arbitrary commutative groups. -/
local instance (priority := high) divisorGroup : Group (divisor R) :=
  (inferInstance : CommGroup (divisor R)).toGroup

def forget : divisor R →* (NFFractionalIdeal L)ˣ :=
  (MonoidHom.fst _ _).comp (divisor R).subtype

def component (w : R) : divisor R →* Factor w.val where
  toFun x := x.val.2 w
  map_one' := rfl
  map_mul' _ _ := rfl

def exponent (x : divisor R) (w : FinitePrime L) : ℤ :=
  FractionalIdeal.count L w (forget R x).val

theorem exponent_component (x : divisor R) (w : R) :
    exponent R x w.val = ordFactor w.val (component R w x) := x.property w

theorem exponent_cofinite (x : divisor R) : ∀ᶠ w in cofinite, exponent R x w = 0 :=
  FractionalIdeal.finite_factors _

@[simp] theorem exponent_one (w : FinitePrime L) : exponent R 1 w = 0 :=
  FractionalIdeal.count_one L w

theorem exponent_mul (x y : divisor R) (w : FinitePrime L) :
    exponent R (x * y) w = exponent R x w + exponent R y w :=
  FractionalIdeal.count_mul L w (forget R x).ne_zero (forget R y).ne_zero

theorem exponent_div (x y : divisor R) (w : FinitePrime L) :
    exponent R (x / y) w = exponent R x w - exponent R y w := by
  rw [div_eq_mul_inv,exponent_mul,sub_eq_add_neg]
  simp only [exponent,map_inv,Units.val_inv_eq_inv_val,FractionalIdeal.count_inv]

@[ext] theorem divisor_ext {x y : divisor R} (h : ∀ w, exponent R x w = exponent R y w)
    (hc : ∀ w, component R w x = component R w y) : x = y := by
  apply Subtype.ext
  exact Prod.ext (Units.ext (fractionalIdeal_eq_of_counts x.val.1.ne_zero y.val.1.ne_zero h))
    (funext hc)

def singleton (L : Type) [Field L] [NumberField L] : Lˣ →* (NFFractionalIdeal L)ˣ :=
  Units.map (FractionalIdeal.spanSingleton (𝓞 L)⁰ (P:=L)).toMonoidHom

def diagonal : Lˣ →* divisor R where
  toFun x := ⟨(singleton L x,fun w => cls w.val x),fun w => (ordPrime_eq_count w.val x).symm⟩
  map_one' := Subtype.ext (Prod.ext (map_one (singleton L)) (funext fun w => map_one (cls w.val)))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul (singleton L) x y)
    (funext fun w => map_mul (cls w.val) x y))

@[simp] theorem exponent_diagonal (x : Lˣ) (w : FinitePrime L) :
    exponent R (diagonal R x) w = ordPrime L w x := (ordPrime_eq_count w x).symm

@[simp] theorem component_diagonal (x : Lˣ) (w : R) :
    component R w (diagonal R x) = cls w.val x := rfl

theorem forget_diagonal : (forget R).comp (diagonal R) = singleton L := rfl

/-- Assemble a divisor from its exponents and compatible local data. -/
def assemble (f : FinitePrime L → ℤ) (hf : ∀ᶠ w in cofinite, f w = 0)
    (a : ∀ w : R, Factor w.val) (ha : ∀ w : R, f w.val = ordFactor w.val (a w)) : divisor R :=
  ⟨(Units.mk0 (∏ᶠ w : FinitePrime L,(w.asIdeal : NFFractionalIdeal L)^f w)
      (finprod_ne_zero fun w => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)),a),
    fun w => (FractionalIdeal.count_finprod L w.val f hf).trans (ha w)⟩

@[simp] theorem exponent_assemble (f : FinitePrime L → ℤ) (hf : ∀ᶠ w in cofinite, f w = 0)
    (a : ∀ w : R, Factor w.val) (ha : ∀ w : R, f w.val = ordFactor w.val (a w))
    (w : FinitePrime L) : exponent R (assemble R f hf a ha) w = f w :=
  FractionalIdeal.count_finprod L w f hf

@[simp] theorem component_assemble (f : FinitePrime L → ℤ) (hf : ∀ᶠ w in cofinite, f w = 0)
    (a : ∀ w : R, Factor w.val) (ha : ∀ w : R, f w.val = ordFactor w.val (a w))
    (w : R) : component R w (assemble R f hf a ha) = a w := rfl

section Action

variable [IsGalois K L] (hd : Module.finrank K L = 3)
  (he : ∀ w : R, w.val.asIdeal.ramificationIdx (𝓞 K) = 3)
  (σ : L ≃ₐ[K] L)

local notation "τ" => transportedFinitePrime σ.toRingEquiv

include hd in
theorem transported_three (w : FinitePrime L) : τ (τ (τ w)) = w := by
  apply valuation_injective L
  ext x
  rw [transportedFinitePrime_valuation,transportedFinitePrime_valuation,
    transportedFinitePrime_valuation]
  change w.valuation L ((σ^3) x) = _
  rw [sigma_three hd]
  rfl

include hd in
theorem transported_injective : Function.Injective τ := by
  intro w u h
  rw [←transported_three hd σ w,←transported_three hd σ u,h]

omit [IsGalois K L] in
theorem transported_under (w : FinitePrime L) : underPrime K (τ w) = underPrime K w := by
  let := conjugate_liesOver w (underPrime K w) σ
  exact underPrime_eq _ _

include hd he in
theorem transported_fixed (w : R) : τ w.val = w.val := by
  apply valuation_injective L
  ext x
  rw [transportedFinitePrime_valuation]
  exact value_galois w.val (underPrime K w.val) hd (he w) σ x

def localAction (w : R) : Factor w.val →* Factor w.val :=
  act w.val σ (preserves w.val (underPrime K w.val) hd (he w) σ)

theorem ordFactor_localAction (w : R) (a : Factor w.val) :
    ordFactor w.val (localAction R hd he σ w a) = ordFactor w.val a := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ a
  exact ord_eq_of_value_eq w.val (onUnits σ x) x
    (value_galois w.val (underPrime K w.val) hd (he w) σ x)

def transport (x : divisor R) : divisor R :=
  assemble R (fun w => exponent R x (τ w))
    ((transported_injective hd σ).tendsto_cofinite.eventually (exponent_cofinite R x))
    (fun w => localAction R hd he σ w (component R w x))
    (fun w => by rw [transported_fixed R hd he σ w, ordFactor_localAction,exponent_component])

theorem exponent_transport (x : divisor R) (w : FinitePrime L) :
    exponent R (transport R hd he σ x) w = exponent R x (τ w) :=
  exponent_assemble R _ _ _ _ _

theorem component_transport (x : divisor R) (w : R) :
    component R w (transport R hd he σ x) = localAction R hd he σ w (component R w x) := rfl

def action : divisor R →* divisor R where
  toFun := transport R hd he σ
  map_one' := by
    apply divisor_ext R
    · intro w
      rw [exponent_transport,exponent_one,exponent_one]
    · intro w
      rw [component_transport,map_one,map_one]
  map_mul' x y := by
    apply divisor_ext R
    · intro w
      rw [exponent_transport,exponent_mul,exponent_mul,exponent_transport,exponent_transport]
    · intro w
      rw [component_transport,map_mul,map_mul,map_mul,component_transport,component_transport]

local notation "t" => action R hd he σ

@[simp] theorem exponent_action (x : divisor R) (w : FinitePrime L) :
    exponent R (t x) w = exponent R x (τ w) :=
  exponent_transport R hd he σ x w

@[simp] theorem component_action (x : divisor R) (w : R) :
    component R w (t x) = localAction R hd he σ w (component R w x) := rfl

theorem action_three (x : divisor R) : t (t (t x)) = x := by
  apply divisor_ext R
  · intro w
    rw [exponent_action,exponent_action,exponent_action,transported_three hd σ]
  · intro w
    exact act_three w.val (underPrime K w.val) hd (he w) σ (component R w x)

theorem equivariant (x : Lˣ) : diagonal R (onUnits σ x) = t (diagonal R x) := by
  apply divisor_ext R
  · intro w
    rw [exponent_action,exponent_diagonal,exponent_diagonal]
    have h := transportedFinitePrime_valuation σ.toRingEquiv w x
    change (τ w).valuation L x = w.valuation L (onUnits σ x) at h
    rw [valuation_eq_exp_coeffOrder _ x.ne_zero, valuation_eq_exp_coeffOrder _ (onUnits σ x).ne_zero,
      coeffOrder_unit,coeffOrder_unit,WithZero.exp_injective.eq_iff,neg_inj] at h
    exact h.symm
  · intro w
    rfl

end Action

/-- Solve the difference equation on a permutation module while prescribing
the values at finitely many fixed coordinates. -/
private theorem integral_difference {ι : Type} (S : Finset ι) (p : ι → ι)
    (h3 : ∀ w, p (p (p w)) = w) (hf : ∀ w : S, p w.val = w.val)
    (x : ι → ℤ) (hx : ∀ᶠ w in cofinite, x w = 0)
    (hn : ∀ w, x w + x (p w) + x (p (p w)) = 0) (z : S → ℤ) :
    ∃ y : ι → ℤ, (∀ᶠ w in cofinite, y w = 0) ∧ (∀ w : S, y w.val = z w) ∧
      ∀ w, y (p w) - y w = x w := by
  have hi : Function.Injective p := fun a b h => (h3 a).symm.trans
    ((congrArg p (congrArg p h)).trans (h3 b))
  let y := fun w : ι => if hw : w ∈ S then z ⟨w,hw⟩ else (x (p (p w)) - x w) / 3
  refine ⟨y,?_,?_,?_⟩
  · have hc := hi.tendsto_cofinite
    filter_upwards [S.eventually_cofinite_notMem,hx,hc.eventually (hc.eventually hx)] with w hw hw₁ hw₂
    simp only [y,dite_eq_right hw,hw₁,hw₂,sub_zero,Int.zero_ediv]
  · intro w
    simp only [y,dite_eq_left w.property]
  · intro w
    have h := hn w
    by_cases hw : w ∈ S
    · have hw' : p w = w := hf ⟨w,hw⟩
      rw [hw',hw'] at h
      rw [hw']
      omega
    · have hw' : p w ∉ S := by
        intro hm
        have hm' : p (p w) = p w := hf ⟨p w,hm⟩
        exact hw ((hi hm') ▸ hm)
      simp only [y,dite_eq_right hw,dite_eq_right hw',h3]
      omega

section Exact
set_option maxHeartbeats 500000

variable [IsGalois K L] (hd : Module.finrank K L = 3)
  (he : ∀ w : R, w.val.asIdeal.ramificationIdx (𝓞 K) = 3)
  (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (ht : ∀ w : R, (3 : 𝓞 L) ∉ w.val.asIdeal)

local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "t" => action R hd he σ

theorem exponent_norm (x : divisor R) (w : FinitePrime L) :
    exponent R (cyclicNorm (A:=divisor R) t x) w =
      exponent R x w + exponent R x (τ w) + exponent R x (τ (τ w)) := by
  change exponent R (x * t x * t (t x)) w = _
  rw [exponent_mul,exponent_mul,exponent_action,exponent_action,exponent_action]

theorem component_norm (x : divisor R) (w : R) :
    component R w (cyclicNorm (A:=divisor R) t x) = cyclicNorm (A:=Factor w.val) (localAction R hd he σ w) (component R w x) :=
  rfl

include hσ ht in
theorem local_exact (w : R) :
    (cyclicNorm (A:=Factor w.val) (localAction R hd he σ w)).ker =
      (cyclicDiff (A:=Factor w.val) (localAction R hd he σ w)).range :=
  norm_ker w.val (underPrime K w.val) hd (he w) σ hσ (ht w)

include hσ ht in
/-- Away from the selected primes take an integral antiderivative of the
cyclic difference. On a norm-zero orbit the two successive numerators
differ by exactly three times the required exponent, so integer division
by three gives the required difference even for negative exponents. -/
theorem norm_exact :
    (cyclicNorm (A:=divisor R) t).ker = (cyclicDiff (A:=divisor R) t).range := by
  apply le_antisymm
  swap
  · exact difference_killed (A:=divisor R) t (action_three R hd he σ)
  intro x hx
  have hn : cyclicNorm (A:=divisor R) t x = 1 := hx
  have hxw (w : FinitePrime L) :
      exponent R x w + exponent R x (τ w) + exponent R x (τ (τ w)) = 0 := by
    rw [←exponent_norm R hd he σ,hn,exponent_one]
  have hlocal (w : R) : component R w x ∈ (cyclicDiff (A:=Factor w.val) (localAction R hd he σ w)).range := by
    rw [←local_exact R hd he σ hσ ht w,MonoidHom.mem_ker,←component_norm,hn,map_one]
  choose a ha using (fun w : R => show ∃ z, cyclicDiff (A:=Factor w.val) (localAction R hd he σ w) z =
    component R w x from hlocal w)
  obtain ⟨f,hf,hfa,hdiff⟩ := integral_difference R τ (transported_three hd σ)
    (transported_fixed R hd he σ) (exponent R x) (exponent_cofinite R x) hxw
    (fun w => ordFactor w.val (a w))
  let y := assemble R f hf a hfa
  refine ⟨y,divisor_ext R ?_ ?_⟩
  · intro w
    change exponent R (t y / y) w = _
    rw [exponent_div,exponent_action]
    rw [show exponent R y (τ w) = f (τ w) from exponent_assemble R f hf a hfa _,
      show exponent R y w = f w from exponent_assemble R f hf a hfa _]
    exact hdiff w
  · intro w
    change component R w (t y / y) = _
    rw [map_div,component_action]
    rw [show component R w y = a w from rfl]
    exact ha w

end Exact

section Local

variable [IsGalois K L] (hd : Module.finrank K L = 3)
  (he : ∀ w : R, w.val.asIdeal.ramificationIdx (𝓞 K) = 3)
  (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "t" => action R hd he σ
local notation "N" => cyclicNorm (A:=divisor R) t
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap K L))
local notation "Nm" => Units.map (Algebra.norm K (S:=L))

include hσ in
theorem norm_diagonal (x : Lˣ) : N (diagonal R x) = diagonal R (ι (Nm x)) := by
  have hc := norm_commute (D:=divisor R) (diagonal R) (onUnits σ) t (equivariant R hd he σ)
  rw [←MonoidHom.comp_apply,←hc,MonoidHom.comp_apply]
  exact congrArg (diagonal R) (Units.ext (onUnits_norm hd σ hσ x))

omit [IsGalois K L] in
theorem cofinite_under : Tendsto (underPrime K (K:=L)) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro v
  exact Set.finite_coe_iff.mp (primeFiber_finite (K:=L) v)

include hσ in
/-- A local norm polynomial solution at every finite prime yields a norm on
the full divisor group. A separate approximation is used on each fiber of
contraction. Trivial fibers outside the finite support need no approximation. -/
theorem local_norm (b : Module.Basis (Fin 3) K L) (a : Kˣ)
    (ha : ∀ v : FinitePrime K, ∃ u, normAt b (algebraMap K (LocalField v)) u =
      algebraMap K (LocalField v) a) :
    diagonal R (ι a) ∈ (N).range := by
  choose z hz using fun v => approximate_norm v b a (ha v)
  let r := R.image (underPrime K)
  let x := fun v : FinitePrime K => if ordPrime K v a = 0 ∧ v ∉ r then (1 : Lˣ) else z v
  have hv (v : FinitePrime K) : v.valuation K (Nm (x v)) = v.valuation K a := by
    dsimp only [x]
    split
    · next h =>
      rw [map_one,Units.val_one,map_one,valuation_eq_exp_coeffOrder v a.ne_zero,
        coeffOrder_unit,h.1,neg_zero,WithZero.exp_zero]
    · exact value_of_cls_eq v (hz v)
  have hx : ∀ᶠ v in cofinite, x v = 1 := by
    filter_upwards [ordPrime_cofinite a,r.eventually_cofinite_notMem] with v h h'
    exact ite_eq_left ⟨h,h'⟩
  let f := fun w : FinitePrime L => ordPrime L w (x (underPrime K w))
  have hf : ∀ᶠ w in cofinite, f w = 0 := by
    filter_upwards [(cofinite_under (K:=K) (L:=L)).eventually hx] with w hw
    simp [f,hw,ordPrime]
  let l := fun w : R => cls w.val (x (underPrime K w.val))
  have hl (w : R) : f w.val = ordFactor w.val (l w) := rfl
  let y := assemble R f hf l hl
  have hy (w : FinitePrime L) : exponent R y w = f w := exponent_assemble R f hf l hl w
  refine ⟨y,divisor_ext R ?_ ?_⟩
  · intro w
    have hw : exponent R (N y) w =
        exponent R (N (diagonal R (x (underPrime K w)))) w := by
      rw [exponent_norm,exponent_norm,hy,hy,hy]
      simp only [f,exponent_diagonal,transported_under σ]
    rw [hw,norm_diagonal R hd he σ hσ,exponent_diagonal,exponent_diagonal]
    apply ord_eq_of_value_eq
    change w.valuation L (algebraMap K L (Nm (x (underPrime K w)))) =
      w.valuation L (algebraMap K L a)
    rw [←valuation_liesOver L (underPrime K w) w,←valuation_liesOver L (underPrime K w) w,hv]
  · intro w
    have hw : component R w (N y) =
        component R w (N (diagonal R (x (underPrime K w.val)))) := by
      rw [component_norm,component_norm]
      rw [show component R w y = l w from rfl,component_diagonal]
    rw [hw,norm_diagonal R hd he σ hσ,component_diagonal,component_diagonal]
    apply (ofBase_eq_iff w.val (underPrime K w.val) (he w) _ _).mpr
    have hm : underPrime K w.val ∈ r := Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩
    rw [show x (underPrime K w.val) = z (underPrime K w.val) from ite_eq_right (fun h => h.2 hm)]
    exact hz _

end Local

section Index
open Subgroup

/-- Above a fixed valuation, the remaining data lie in a finite residue field. -/
theorem finite_zero_order (w : FinitePrime L) :
    Finite {a : Factor w // ordFactor w a = 0} := by
  let U := {a : Factor w // ordFactor w a = 0}
  choose x hx using fun a : U => QuotientGroup.mk'_surjective (CubicTameNorm.principal w) a.val
  have hv (a : U) : w.valuation L (x a) = 1 := by
    have he : ordPrime L w (x a) = 0 := (congrArg (ordFactor w) (hx a)).trans a.property
    rw [valuation_eq_exp_coeffOrder _ (x a).ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  let y := fun a : U => (⟨algebraMap L (LocalField w) (x a),by
    change localValuation w _ ≤ 1
    rw [localValuation_algebraMap,hv]⟩ : LocalIntegers w)
  have : Finite (LocalIntegers w ⧸ localResidueIdeal w 1) := Nat.finite_of_card_ne_zero (by
    rw [localResidueQuotient_card,pow_one]
    exact Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨w.asIdeal,mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
  apply Finite.of_injective (fun a : U => Ideal.Quotient.mk (localResidueIdeal w 1) (y a))
  intro a b h
  have hm := Ideal.Quotient.eq.mp h
  change localValuation w (algebraMap L (LocalField w) (x a) -
      algebraMap L (LocalField w) (x b)) ≤ residueThreshold 1 at hm
  rw [←map_sub,localValuation_algebraMap] at hm
  apply Subtype.ext
  rw [←hx a,←hx b]
  apply (cls_eq w _ _).mpr
  refine hm.trans_lt ?_
  rw [hv,residueThreshold,←WithZero.exp_zero,WithZero.exp_lt_exp]
  norm_num

theorem finite_forget_ker : Finite (forget R).ker := by
  let G := fun w : R => {a : Factor w.val // ordFactor w.val a = 0}
  have hf (w : R) : Finite (G w) := finite_zero_order w.val
  have ho (x : (forget R).ker) (w : R) : ordFactor w.val (component R w x.val) = 0 := by
    rw [←exponent_component,exponent,show forget R x.val = 1 from x.property]
    exact FractionalIdeal.count_one _ _
  let b := fun x : (forget R).ker => fun w : R => (⟨component R w x.val,ho x w⟩ : G w)
  apply Finite.of_injective b
  intro x y h
  apply Subtype.ext
  apply divisor_ext R
  · intro w
    rw [exponent,exponent,show forget R x.val = 1 from x.property,
      show forget R y.val = 1 from y.property]
  · intro w
    exact congrArg Subtype.val (congrFun h w)

theorem singleton_range :
    (singleton L).range = (ClassGroup.mk L (R:=𝓞 L)).ker := by
  ext I
  rw [MonoidHom.mem_ker,ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,h⟩
    have hn : x ≠ 0 := by
      intro he
      rw [he,map_zero] at h
      exact I.ne_zero h
    exact ⟨Units.mk0 x hn,Units.ext h.symm⟩

theorem diagonal_finite : (diagonal R).range.index ≠ 0 := by
  have := finite_forget_ker R
  rw [←Subgroup.relIndex_top_right,←index_factor (A:=divisor R) (forget R) (diagonal R).range ⊤ le_top,inf_top_eq,
    MonoidHom.map_range,forget_diagonal,singleton_range]
  apply mul_ne_zero
  · exact Subgroup.index_ne_zero_of_finite
  · have h : (ClassGroup.mk L (R:=𝓞 L)).ker.index ≠ 0 := by
      rw [Subgroup.index_ker]
      exact Nat.card_pos.ne'
    exact fun hz => h (Subgroup.index_eq_zero_of_relIndex_eq_zero hz)

theorem diagonal_ker_finite : (diagonal R).ker.relIndex (singleton L).ker ≠ 0 := by
  have := finite_forget_ker R
  have h : (singleton L).ker.map (diagonal R) ≤ (forget R).ker := by
    rw [Subgroup.map_le_iff_le_comap,MonoidHom.comap_ker,forget_diagonal]
  rw [Subgroup.relIndex_ker]
  let : Finite ((singleton L).ker.map (diagonal R)) :=
    Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  exact Nat.card_pos.ne'

theorem diagonal_ker_le : (diagonal R).ker ≤ (singleton L).ker := by
  intro x hx
  rw [MonoidHom.mem_ker,←forget_diagonal R,MonoidHom.comp_apply,
    show diagonal R x = 1 from hx,map_one]

end Index

section Ramified
set_option maxHeartbeats 500000

/-- All ramified finite primes upstairs. -/
def ramified (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Finset (FinitePrime L) :=
  ((ramificationSupport K L).biUnion (fun v => primesAbove (K:=L) v)).filter
    (fun w => w.asIdeal.ramificationIdx (𝓞 K) ≠ 1)

@[simp] theorem mem_ramified (w : FinitePrime L) :
    w ∈ ramified K L ↔ w.asIdeal.ramificationIdx (𝓞 K) ≠ 1 := by
  rw [ramified,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hm : underPrime K w ∈ ramificationSupport K L :=
    Classical.byContradiction fun hn => h (ramificationIdx_eq_one_outside w hn)
  exact Finset.mem_biUnion.mpr ⟨underPrime K w,hm,(mem_primesAbove _ _).mpr rfl⟩

variable [IsGalois K L] (hd : Module.finrank K L = 3)

include hd in
theorem ramified_three (w : ramified K L) : w.val.asIdeal.ramificationIdx (𝓞 K) = 3 := by
  let v := underPrime K w.val
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) v.asIdeal w.val.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.val.asIdeal (L ≃ₐ[K] L)] at h
  have hdiv := Subgroup.card_subgroup_dvd_card (w.val.asIdeal.inertia (L ≃ₐ[K] L))
  rw [h,IsGalois.card_aut_eq_finrank,hd] at hdiv
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv).resolve_left
    ((mem_ramified (K:=K) w.val).mp w.property)

variable (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
local notation "S" => ramified K L
local notation "t" => action S hd (ramified_three hd) σ
local notation "s" => onUnits σ

include hσ in
/-- For a tame cyclic cubic, just the unit ratio and the upper bound for the
index on fixed divisors remain in this reduction to the global field norm. -/
theorem global_norm
    (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hu : unitIndex (diagonal S).ker (cyclicNorm s) (cyclicDiff s) ≠ 0)
    (hr : unitIndex (diagonal S).ker (cyclicDiff s) (cyclicNorm s) =
      3 * unitIndex (diagonal S).ker (cyclicNorm s) (cyclicDiff s))
    (hQ : baseNormIndex (D:=divisor S) (diagonal S) t K ≤ 3)
    (b : Module.Basis (Fin 3) K L) (a : Kˣ)
    (ha : ∀ v : FinitePrime K, ∃ u, normAt b (algebraMap K (LocalField v)) u =
      algebraMap K (LocalField v) a) :
    ∃ x : Lˣ, Algebra.norm K (x:L) = (a:K) := by
  have he := ramified_three hd
  have ht' (w : S) : (3 : 𝓞 L) ∉ w.val.asIdeal :=
    fun h => (mem_ramified (K:=K) w.val).mp w.property (ht w.val h)
  exact global_norm_of_index_le_three (D:=divisor S) hd σ hσ (diagonal S) t (diagonal_finite S)
    (equivariant S hd he σ) (action_three S hd he σ) (norm_exact S hd he σ hσ ht')
    hu hr hQ a (local_norm S hd he σ hσ b a ha)

end Ramified

end SelmerRank.CubicDivisor
