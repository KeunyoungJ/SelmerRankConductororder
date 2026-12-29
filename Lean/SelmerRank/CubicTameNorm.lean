import SelmerRank.GlobalInertiaResidue
import SelmerRank.FinitePlaceTransport
import SelmerRank.LocalResidueQuotient
import Mathlib.RingTheory.Norm.Transitivity

/-!
The factor at a totally ramified tame prime for the cyclic cubic norm problem.
We work over the number field itself, modulo the principal units at the prime.
This retains the valuation and the first nonzero residue class. The last part
also gives the inert valuation condition from a solution of the norm polynomial.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank.CubicTameNorm
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (w : FinitePrime L)
local notation "ν" => w.valuation L

private theorem principal_value {x : L} (hx : ν (x-1) < 1) : ν x = 1 := by
  have h : ν (x-1) < ν 1 := by rwa [map_one]
  exact ((ν).map_eq_of_sub_lt h).trans (map_one _)

def principal : Subgroup Lˣ where
  carrier := {x | ν ((x:L)-1) < 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ν ((x:L)-1) < 1 at hx
    change ν ((y:L)-1) < 1 at hy
    change ν ((x:L)*(y:L)-1) < 1
    rw [show (x:L)*(y:L)-1 = ((x:L)-1)*y+((y:L)-1) by ring]
    exact (ν).map_add_lt (by rw [map_mul,principal_value w hy,mul_one]; exact hx) hy
  inv_mem' {x} hx := by
    change ν ((x:L)-1) < 1 at hx
    change ν (↑(x⁻¹)-1) < 1
    rw [Units.val_inv_eq_inv_val]
    rw [show (x:L)⁻¹-1 = -((x:L)-1)*(x:L)⁻¹ by field_simp; ring,
      map_mul,Valuation.map_neg,map_inv₀,principal_value w hx,inv_one,mul_one]
    exact hx

abbrev Factor := Lˣ ⧸ principal w
abbrev cls : Lˣ →* Factor w := QuotientGroup.mk' (principal w)

theorem cls_eq (x y : Lˣ) : cls w x = cls w y ↔ ν ((x:L)-y) < ν y := by
  change (↑x : Lˣ ⧸ principal w) = ↑y ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  change ν (↑(x/y)-1) < 1 ↔ _
  rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,←div_eq_mul_inv]
  rw [div_sub_one y.ne_zero,map_div₀,div_lt_iff₀ (lt_of_le_of_ne zero_le ((ν).ne_zero_iff.mpr y.ne_zero).symm),one_mul]

theorem value_of_cls_eq {x y : Lˣ} (h : cls w x = cls w y) : ν x = ν y :=
  (ν).map_eq_of_sub_lt ((cls_eq w _ _).mp h)

local notation "B" => Valuation.valuationSubring (w.valuation L)
local notation "r" => IsLocalRing.residue (Valuation.valuationSubring (w.valuation L))

private theorem residue_iff {x y : Lˣ} (hx : ν x = 1) (hy : ν y = 1) :
    r ⟨x,hx.le⟩ = r ⟨y,hy.le⟩ ↔ cls w x = cls w y := by
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff,cls_eq]
  change ν ((x:L)-y) < 1 ↔ ν ((x:L)-y) < ν y
  rw [hy]

def ofBase (K : Type) [Field K] [Algebra K L] : Kˣ →* Factor w :=
  (cls w).comp (Units.map (algebraMap K L).toMonoidHom)

variable (v : FinitePrime K) [w.asIdeal.LiesOver v.asIdeal]
variable [IsGalois K L] (hd : Module.finrank K L = 3)
  (he : w.asIdeal.ramificationIdx (𝓞 K) = 3)

include v hd he in
private theorem inertia_all (σ : L ≃ₐ[K] L) : σ ∈ w.asIdeal.inertia (L ≃ₐ[K] L) := by
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) v.asIdeal w.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (L ≃ₐ[K] L),
    he,←hd,←IsGalois.card_aut_eq_finrank] at h
  rw [Subgroup.eq_top_of_card_eq _ h]
  trivial

def onUnits (σ : L ≃ₐ[K] L) : Lˣ →* Lˣ := Units.map σ.toMulEquiv.toMonoidHom

include v hd he in
theorem unit_inertia (σ : L ≃ₐ[K] L) (x : Lˣ) (hx : ν x = 1) :
    cls w (onUnits σ x) = cls w x := by
  have h := globalInertia_fraction_residue w ⟨σ,inertia_all w v hd he σ⟩ x hx.le
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff] at h
  rw [cls_eq,hx]
  exact h

include v hd he in
theorem value_galois (σ : L ≃ₐ[K] L) (x : L) : ν (σ x) = ν x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a,ha⟩ := v.valuation_surjective K (ν x)
  have h : ν (algebraMap K L a) = ν x ^ 3 := by rw [←valuation_liesOver L v w,he,ha]
  have hn : ν x ^ 3 ≠ 0 := pow_ne_zero _ ((ν).ne_zero_iff.mpr hx)
  have hu : ν (x^3 / algebraMap K L a) = 1 := by
    rw [map_div₀,map_pow,h,div_self hn]
  let y : Lˣ := Units.mk0 (x^3 / algebraMap K L a) (fun hz => by rw [hz,map_zero] at hu; exact zero_ne_one hu)
  have hy : ν (σ (x^3 / algebraMap K L a)) = 1 :=
    (value_of_cls_eq w (unit_inertia w v hd he σ y hu)).trans hu
  rw [map_div₀,map_pow,σ.commutes,map_div₀,map_pow,h,div_eq_one_iff_eq hn] at hy
  exact (pow_left_inj₀ zero_le zero_le (by decide : (3:ℕ) ≠ 0)).mp hy

include v hd he in
theorem preserves (σ : L ≃ₐ[K] L) :
    principal w ≤ (principal w).comap (onUnits σ) := by
  intro x hx
  change ν (σ x-1) < 1
  rw [←map_one σ,←map_sub,value_galois w v hd he]
  exact hx

def act (σ : L ≃ₐ[K] L) (hσ : principal w ≤ (principal w).comap (onUnits σ)) :
    Factor w →* Factor w := QuotientGroup.map _ _ _ hσ

variable (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (ht : (3:𝓞 L) ∉ w.asIdeal)

include hd in
theorem sigma_three : σ^3 = 1 := by
  rw [←hd,←IsGalois.card_aut_eq_finrank]
  exact pow_card_eq_one'

include hd hσ in
theorem fixed_element (x : L) (hx : σ x = x) : ∃ a : K, algebraMap K L a = x := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hz : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,orderOf_eq_prime (sigma_three hd σ) hσ,
      IsGalois.card_aut_eq_finrank,hd]
  have hsub : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) x :=
    Subgroup.zpowers_le.mpr hx
  rw [hz] at hsub
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).mpr (fun τ => hsub (Subgroup.mem_top τ))

include v hd he hσ ht in
theorem fixed_iff (d : Factor w) :
    act w σ (preserves w v hd he σ) d = d ↔ ∃ y : Kˣ, ofBase w K y = d := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (principal w) d
  change cls w (onUnits σ x) = cls w x ↔ ∃ y : Kˣ, ofBase w K y = cls w x
  constructor
  · intro hx
    rw [cls_eq] at hx
    change ν (σ x-x) < ν x at hx
    have h₃ : ν 3 = 1 := by
      simpa only [map_ofNat] using (w.valuation_eq_one_iff_notMem (K:=L)).mpr ht
    let z : L := ((x:L)+σ x+σ (σ x))/3
    have hfix : σ z = z := by
      have hh : σ (σ (σ x)) = x := by
        change (σ^3) x = _
        rw [sigma_three hd]
        rfl
      simp only [z,map_div₀,map_add,map_ofNat,hh]
      ring
    obtain ⟨a,ha⟩ := fixed_element hd σ hσ z hfix
    have hz : ν (z-x) < ν x := by
      have hh : ν (σ (σ x) - σ x) < ν x := by
        rw [←map_sub,value_galois w v hd he]
        exact hx
      have h₁ : ν (σ (σ x) - x) < ν x := by
        simpa only [sub_add_sub_cancel] using (ν).map_add_lt hh hx
      rw [show z-x = ((σ x-x) + (σ (σ x)-x))/3 by unfold z; ring,map_div₀,h₃,div_one]
      exact (ν).map_add_lt hx h₁
    have hn : a ≠ 0 := by
      intro he'
      have heq := (ν).map_eq_of_sub_lt hz
      rw [←ha,he',map_zero,map_zero] at heq
      exact ((ν).ne_zero_iff.mpr x.ne_zero) heq.symm
    refine ⟨Units.mk0 a hn,(cls_eq w _ _).mpr ?_⟩
    change ν (algebraMap K L a - x) < ν x
    rwa [ha]
  · rintro ⟨y,hy⟩
    change act w σ (preserves w v hd he σ) (cls w x) = cls w x
    rw [←hy]
    exact congrArg (cls w) (Units.ext (σ.commutes y))

omit [IsGalois K L] in
include v he in
theorem ofBase_eq_iff (x y : Kˣ) :
    ofBase w K x = ofBase w K y ↔ cls v x = cls v y := by
  rw [ofBase,MonoidHom.comp_apply,MonoidHom.comp_apply,cls_eq,cls_eq]
  change ν (algebraMap K L x - algebraMap K L y) < ν (algebraMap K L y) ↔ _
  rw [←map_sub,←valuation_liesOver L v w,←valuation_liesOver L v w,he]
  exact pow_lt_pow_iff_left₀ zero_le zero_le (by decide : (3:ℕ) ≠ 0)

def mapFactor (h : principal v ≤ (ofBase w K).ker) : Factor v →* Factor w :=
  QuotientGroup.lift _ _ h

omit [IsGalois K L] in
include he in
theorem base_principal : principal v ≤ (ofBase w K).ker := by
  intro x hx
  rw [MonoidHom.mem_ker,←map_one (ofBase w K),ofBase_eq_iff w v he,map_one]
  exact (QuotientGroup.eq_one_iff x).mpr hx

omit [IsGalois K L] in
include he in
theorem mapFactor_injective : Function.Injective (mapFactor w v (base_principal w v he)) := by
  intro x y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ y
  exact (ofBase_eq_iff w v he a b).mp

include hd he hσ ht in
theorem fixed_range (d : Factor w) :
    act w σ (preserves w v hd he σ) d = d ↔
      d ∈ (mapFactor w v (base_principal w v he)).range := by
  rw [fixed_iff w v hd he σ hσ ht]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨cls v y,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact ⟨a,rfl⟩

def norm (s : Factor w →* Factor w) : Factor w →* Factor w where
  toFun x := x * s x * s (s x)
  map_one' := by rw [map_one,map_one,one_mul]; exact one_mul (1 : Factor w)
  map_mul' x y := by rw [map_mul,map_mul,mul_mul_mul_comm x y,mul_mul_mul_comm (x*s x) (y*s y)]

def difference (s : Factor w →* Factor w) : Factor w →* Factor w where
  toFun x := s x / x
  map_one' := by simp
  map_mul' x y := by rw [map_mul]; exact (div_mul_div_comm (s x) x (s y) y).symm

include hd he in
theorem act_three (d : Factor w) :
    let s := act w σ (preserves w v hd he σ)
    s (s (s d)) = d := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ d
  apply congrArg (cls w)
  apply Units.ext
  change (σ^3) x = _
  rw [sigma_three hd]
  rfl

include hd he in
theorem difference_norm (d : Factor w) :
    let s := act w σ (preserves w v hd he σ)
    norm w s (difference w s d) = 1 := by
  let s := act w σ (preserves w v hd he σ)
  change s d/d * s (s d/d) * s (s (s d/d)) = 1
  rw [map_div,map_div,show s (s (s d)) = d from act_three w v hd he σ d]
  rw [mul_comm (s d / d),div_mul_div_cancel,div_mul_div_cancel]
  exact div_self' _

include hd he in
theorem norm_one_value (x : Lˣ)
    (hx : norm w (act w σ (preserves w v hd he σ)) (cls w x) = 1) : ν x = 1 := by
  have h : cls w (x * onUnits σ x * onUnits σ (onUnits σ x)) = cls w 1 := by
    rw [map_mul,map_mul,map_one]
    exact hx
  have hν := value_of_cls_eq w h
  change ν ((x:L)*σ x*σ (σ x)) = ν 1 at hν
  rw [map_mul,map_mul,value_galois w v hd he,value_galois w v hd he,
    value_galois w v hd he,map_one] at hν
  apply (pow_left_inj₀ zero_le zero_le (by decide : (3:ℕ) ≠ 0)).mp
  simpa only [pow_succ,pow_zero,one_mul,one_pow] using hν

include hd he in
theorem norm_one_cube (x : Lˣ)
    (hx : norm w (act w σ (preserves w v hd he σ)) (cls w x) = 1) : cls w x ^ 3 = 1 := by
  let s := act w σ (preserves w v hd he σ)
  have h : s (cls w x) = cls w x := unit_inertia w v hd he σ x (norm_one_value w v hd he σ x hx)
  change cls w x * s (cls w x) * s (s (cls w x)) = 1 at hx
  rw [h,h] at hx
  simpa only [pow_succ,pow_zero,one_mul] using hx

private theorem power_of_cube {u x : Lˣ} (hu : ν u = 1) (hx : ν x = 1)
    (h₀ : cls w u ≠ 1) (h₁ : cls w u ^ 3 = 1) (h₂ : cls w x ^ 3 = 1) :
    ∃ i : ℕ, cls w u ^ i = cls w x := by
  let a : B := ⟨u,hu.le⟩
  let b : B := ⟨x,hx.le⟩
  have hp (z : Lˣ) (hz : ν z = 1) (n : ℕ) :
      ν (↑(z^n):L) = 1 := by rw [Units.val_pow_eq_pow_val,map_pow,hz,one_pow]
  have hunit : ν ((1:Lˣ):L) = 1 := map_one _
  have hpow (z : Lˣ) (hz : ν z = 1) (hn : cls w z ^ 3 = 1) :
      r ⟨z,hz.le⟩ ^ 3 = 1 := by
    have h := (residue_iff w (hp z hz 3) hunit).mpr (by rw [map_pow,hn,map_one])
    rw [←map_pow,←map_one r]
    exact h
  have hne : r a ≠ 1 := by
    intro h
    apply h₀
    rw [←map_one (cls w)]
    apply (residue_iff w hu hunit).mp
    rw [←map_one r] at h
    exact h
  have hprime : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpr : IsPrimitiveRoot (r a) 3 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (hpow u hu h₁) hne)
  obtain ⟨i,_,hi⟩ := hpr.eq_pow_of_pow_eq_one (hpow x hx h₂)
  refine ⟨i,?_⟩
  rw [←map_pow]
  apply (residue_iff w (hp u hu i) hx).mp
  rw [←map_pow] at hi
  exact hi

include hd he hσ ht in
theorem difference_uniformizer_ne_one (a : Lˣ) (ha : ν a = WithZero.exp (-1)) :
    difference w (act w σ (preserves w v hd he σ)) (cls w a) ≠ 1 := by
  let s := act w σ (preserves w v hd he σ)
  intro h
  change s (cls w a) / cls w a = 1 at h
  obtain ⟨b,hb⟩ := (fixed_iff w v hd he σ hσ ht (cls w a)).mp (div_eq_one.mp h)
  have hh : ν (algebraMap K L b) = ν a := value_of_cls_eq w hb
  rw [← valuation_liesOver L v w,he,ha] at hh
  have hh' := congrArg WithZero.log hh
  rw [WithZero.log_pow,WithZero.log_exp,Int.nsmul_eq_mul] at hh'
  omega

include hd he hσ ht in
/-- At a totally ramified place away from 3 the kernel of the cyclic norm
on the first residue quotient is the image of the cyclic difference. -/
theorem norm_ker :
    let s := act w σ (preserves w v hd he σ)
    (norm w s).ker = (difference w s).range := by
  let s := act w σ (preserves w v hd he σ)
  ext d
  constructor
  · intro hd'
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ d
    obtain ⟨π,hπ⟩ := w.valuation_exists_uniformizer L
    have hπ₀ : π ≠ 0 := by
      intro h
      rw [h,map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    let a := Units.mk0 π hπ₀
    let u := onUnits σ a / a
    have hu : cls w u = difference w s (cls w a) := map_div (cls w) _ _
    have hn : norm w s (cls w u) = 1 := by
      rw [hu]
      exact difference_norm w v hd he σ (cls w a)
    have hn' : cls w u ≠ 1 :=
      hu.trans_ne (difference_uniformizer_ne_one w v hd he σ hσ ht a hπ)
    obtain ⟨i,hi⟩ := power_of_cube w (norm_one_value w v hd he σ u hn)
      (norm_one_value w v hd he σ x hd') hn' (norm_one_cube w v hd he σ u hn)
      (norm_one_cube w v hd he σ x hd')
    refine ⟨cls w a ^ i,?_⟩
    change difference w s (cls w a ^ i) = cls w x
    rw [map_pow,←hu,hi]
  · rintro ⟨z,rfl⟩
    exact difference_norm w v hd he σ z

include hd hσ in
theorem cyclic_norm (x : L) :
    algebraMap K L (Algebra.norm K x) = x * σ x * σ (σ x) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ho := orderOf_eq_prime (sigma_three hd σ) hσ
  let f : Fin 3 → L ≃ₐ[K] L := fun i => σ^i.val
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,?_⟩
    · intro i j hij
      exact Fin.ext (pow_injOn_Iio_orderOf (x:=σ)
        (by rw [ho]; exact i.isLt) (by rw [ho]; exact j.isLt) hij)
    · rw [Fintype.card_fin,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hd]
  rw [Algebra.norm_eq_prod_automorphisms,
    ←Fintype.prod_equiv (Equiv.ofBijective f hf) (fun i => f i x) (fun τ => τ x) (fun _ => rfl),
    Fin.prod_univ_three]
  simp only [f,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 by rfl,
    pow_zero,pow_one,pow_two]
  rfl

include hd he hσ in
theorem norm_cls (x : Lˣ) :
    norm w (act w σ (preserves w v hd he σ)) (cls w x) =
      ofBase w K (Units.map (Algebra.norm K (S:=L)) x) := by
  change cls w x * cls w (onUnits σ x) * cls w (onUnits σ (onUnits σ x)) = _
  rw [←map_mul,←map_mul]
  exact congrArg (cls w) (Units.ext (cyclic_norm hd σ hσ x).symm)

/-- The cubic norm polynomial is evaluated over a field or any completion
by base change of the three matrices of multiplication in a fixed basis. -/
def normAt {M : Type} [Field M] (b : Module.Basis (Fin 3) K L) (φ : K →+* M)
    (u : Fin 3 → M) : M :=
  (Matrix.of (fun i j : Fin 3 => ∑ l, u l * φ (Algebra.leftMulMatrix b (b l) i j))).det

omit [IsGalois K L] [NumberField K] [NumberField L] in
theorem normAt_global {M : Type} [Field M] (b : Module.Basis (Fin 3) K L) (φ : K →+* M)
    (x : Fin 3 → K) :
    normAt b φ (φ ∘ x) = φ (Algebra.norm K (∑ i, x i • b i)) := by
  rw [normAt,Algebra.norm_eq_matrix_det b,map_sum,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.sum_apply,map_smul]

omit [IsGalois K L] [NumberField K] [NumberField L] in
theorem continuous_normAt {M : Type} [Field M] [TopologicalSpace M] [IsTopologicalRing M]
    (b : Module.Basis (Fin 3) K L) (φ : K →+* M) : Continuous (normAt b φ) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun u : Fin 3 → M => ∑ l, u l * φ (Algebra.leftMulMatrix b (b l) i j))
  apply continuous_finsetSum
  intro l _
  exact (continuous_apply l).mul continuous_const

omit [IsGalois K L] in
/-- A local solution gives a global field norm with the prescribed valuation
and leading residue at this prime. No global norm principle is used. -/
theorem approximate_norm (b : Module.Basis (Fin 3) K L) (t : Kˣ)
    (ht' : ∃ u, normAt b (algebraMap K (LocalField v)) u = algebraMap K (LocalField v) t) :
    ∃ x : Lˣ, cls v (Units.map (Algebra.norm K (S:=L)) x) = cls v t := by
  let φ := algebraMap K (LocalField v)
  let n := (coeffOrder v t).toNat + 1
  have hdense : DenseRange (fun a : Fin 3 → K => φ ∘ a) :=
    DenseRange.piMap (X:=fun _ : Fin 3 => K) (Y:=fun _ => LocalField v)
      (f:=fun _ => φ) (fun _ => v.denseRange_algebraMap K)
  have hopen := (localValuation_ball_open v n (φ t)).preimage (continuous_normAt b φ)
  obtain ⟨u,hu⟩ := ht'
  have hmem : u ∈ (normAt b φ) ⁻¹' {z | localValuation v (z-φ t) ≤ residueThreshold n} := by
    change localValuation v (normAt b φ u - φ t) ≤ _
    rw [show normAt b φ u = φ t from hu,sub_self,map_zero]
    exact zero_le
  obtain ⟨a,ha⟩ := hdense.exists_mem_open hopen ⟨u,hmem⟩
  let y := ∑ i, a i • b i
  change localValuation v (normAt b φ (φ ∘ a) - φ t) ≤ residueThreshold n at ha
  rw [normAt_global,←map_sub,localValuation_algebraMap] at ha
  have h : v.valuation K (Algebra.norm K y - t) < v.valuation K t := by
    refine ha.trans_lt ?_
    rw [residueThreshold,valuation_eq_exp_coeffOrder v t.ne_zero,WithZero.exp_lt_exp]
    unfold n
    omega
  have hn : Algebra.norm K y ≠ 0 := (v.valuation K).ne_zero_iff.mp
    (((v.valuation K).map_eq_of_sub_lt h).trans_ne ((v.valuation K).ne_zero_iff.mpr t.ne_zero))
  exact ⟨Units.mk0 y (Algebra.norm_ne_zero_iff.mp hn),(cls_eq v _ _).mpr h⟩

include hd he hσ in
theorem local_norm_mem (b : Module.Basis (Fin 3) K L) (t : Kˣ)
    (ht' : ∃ u, normAt b (algebraMap K (LocalField v)) u = algebraMap K (LocalField v) t) :
    ofBase w K t ∈ (norm w (act w σ (preserves w v hd he σ))).range := by
  obtain ⟨x,hx⟩ := approximate_norm v b t ht'
  exact ⟨cls w x,(norm_cls w v hd he σ hσ x).trans ((ofBase_eq_iff w v he _ _).mpr hx)⟩

open scoped NumberField.LiesOver
omit [IsGalois K L] [NumberField K] [NumberField L] in
theorem conjugate_liesOver :
    (transportedFinitePrime σ.toRingEquiv w).asIdeal.LiesOver v.asIdeal := by
  constructor
  rw [Ideal.over_def w.asIdeal v.asIdeal]
  ext a
  rw [Ideal.mem_under,Ideal.mem_under]
  change algebraMap (𝓞 K) (𝓞 L) a ∈ w.asIdeal ↔
    RingOfIntegers.mapRingEquiv σ.toRingEquiv (algebraMap (𝓞 K) (𝓞 L) a) ∈ w.asIdeal
  have ha : RingOfIntegers.mapRingEquiv σ.toRingEquiv (algebraMap (𝓞 K) (𝓞 L) a) =
      algebraMap (𝓞 K) (𝓞 L) a := by
    apply RingOfIntegers.coe_injective
    exact σ.commutes (a:K)
  rw [ha]

include hd hσ in
theorem inert_order (hw : ∀ u : FinitePrime L, u.asIdeal.LiesOver v.asIdeal → u = w)
    (hw₁ : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (b : Module.Basis (Fin 3) K L) (t : Kˣ)
    (ht' : ∃ u, normAt b (algebraMap K (LocalField v)) u = algebraMap K (LocalField v) t) :
    (3:ℤ) ∣ coeffOrder v t := by
  obtain ⟨x,hx⟩ := approximate_norm v b t ht'
  have hσ' (z : L) : ν (σ z) = ν z := by
    have hv := transportedFinitePrime_valuation σ.toRingEquiv w z
    rw [hw _ (conjugate_liesOver w v σ)] at hv
    exact hv.symm
  have hv : v.valuation K (Algebra.norm K (x:L)) = v.valuation K t :=
    value_of_cls_eq v hx
  have h : v.valuation K t = ν x ^ 3 := by
    rw [←hv,←pow_one (v.valuation K _),←hw₁,valuation_liesOver L v w,cyclic_norm hd σ hσ,
      map_mul,map_mul,hσ',hσ',hσ',pow_succ,pow_two]
  rw [valuation_eq_exp_coeffOrder _ t.ne_zero,valuation_eq_exp_coeffOrder _ x.ne_zero,
    ←WithZero.exp_nsmul,WithZero.exp_injective.eq_iff,Int.nsmul_eq_mul] at h
  exact ⟨coeffOrder w x,by omega⟩

end SelmerRank.CubicTameNorm
