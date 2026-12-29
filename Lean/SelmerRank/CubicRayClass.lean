import SelmerRank.CubicFixedDivisor
import SelmerRank.CubicRayGeometry
import SelmerRank.CubicIdealSeries
import SelmerRank.FractionalCRT
import SelmerRank.IdealMultiplicityCounts

/-! Ideal representatives of the quotient with leading residue data. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank.CubicRayClass
open CubicDivisor CubicTameNorm CubicIdealSeries
variable {K : Type} [Field K] [NumberField K] (R : Finset (FinitePrime K))
local instance (priority := high) rayDivisorGroup : Group (divisor R) :=
  (inferInstance : CommGroup (divisor R)).toGroup

def ideal (I : IntegralContent K) := FractionalIdeal.mk0 K I

theorem count_nonneg (I : IntegralContent K) (v : FinitePrime K) :
    0 ≤ FractionalIdeal.count K v (ideal I).val :=
  FractionalIdeal.count_coe_nonneg K v I.val

theorem count_zero_iff (I : IntegralContent K) (v : FinitePrime K) :
    FractionalIdeal.count K v (ideal I).val = 0 ↔ ¬v.asIdeal ∣ I.val := by
  have hi : (I.val : NFFractionalIdeal K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.property)
  have hv : (v.asIdeal : NFFractionalIdeal K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot
  have he : v.asIdeal ∣ I.val ↔ 1 ≤ FractionalIdeal.count K v (ideal I).val := by
    rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal K,
      fractionalIdeal_le_iff_counts hi hv]
    constructor
    · intro h
      change 1 ≤ FractionalIdeal.count K v (I.val : NFFractionalIdeal K)
      simpa only [FractionalIdeal.count_self] using h v
    · intro h w
      rw [FractionalIdeal.count_maximal]
      by_cases hw : v = w
      · subst w
        rwa [ite_eq_left rfl]
      · rw [ite_eq_right hw]
        exact count_nonneg I w
  rw [he]
  have hp := count_nonneg I v
  omega

def ray (I : IntegralContent K) (hI : Away R I) : divisor R :=
  ⟨(ideal I, fun _ => 1),fun w => by
    rw [ordFactor_one]
    exact (count_zero_iff I w.val).mpr (hI w.val w.property)⟩

@[simp] theorem ray_exponent (I : IntegralContent K) (hI : Away R I) (v : FinitePrime K) :
    exponent R (ray R I hI) v = FractionalIdeal.count K v (ideal I).val := rfl

@[simp] theorem ray_component (I : IntegralContent K) (hI : Away R I) (v : R) :
    component R v (ray R I hI) = 1 := rfl

theorem ray_one : ray R 1 (away_one R) = 1 := by
  apply divisor_ext R
  · intro v
    rw [ray_exponent,exponent_one,ideal,map_one,Units.val_one,FractionalIdeal.count_one]
  · intro w
    rfl

theorem ray_mul (I J : IntegralContent K) (hI : Away R I) (hJ : Away R J) (h : Away R (I*J)) :
    ray R (I*J) h = ray R I hI * ray R J hJ := by
  apply divisor_ext R
  · intro v
    rw [exponent_mul,ray_exponent,ray_exponent,ray_exponent,ideal,map_mul,Units.val_mul,
      FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _)]
    rfl
  · intro w
    rw [map_mul,ray_component,ray_component,ray_component]
    exact (one_mul (1 : Factor w.val)).symm

theorem ray_prime (v : FinitePrime K) (h : Away R (prime v)) (w : FinitePrime K) :
    exponent R (ray R (prime v) h) w = if w = v then 1 else 0 := by
  rw [ray_exponent]
  change FractionalIdeal.count K w (v.asIdeal : NFFractionalIdeal K) = _
  rw [FractionalIdeal.count_maximal]
  simp [eq_comm]

theorem integral_of_nonneg (I : (NFFractionalIdeal K)ˣ)
    (hI : ∀ v : FinitePrime K, 0 ≤ FractionalIdeal.count K v I.val) :
    ∃ J : IntegralContent K, ideal J = I := by
  let f := fun v : FinitePrime K => (FractionalIdeal.count K v I.val).toNat
  have hf : ∀ᶠ v in cofinite, f v = 0 := by
    filter_upwards [FractionalIdeal.finite_factors I.val] with v hv
    simp [f,hv]
  have hn := idealOfOrders_nonzero f hf
  let J : IntegralContent K := ⟨idealOfOrders f,mem_nonZeroDivisors_of_ne_zero hn⟩
  refine ⟨J,Units.ext ?_⟩
  apply le_antisymm
  · rw [fractionalIdeal_le_iff_counts (ideal J).ne_zero I.ne_zero]
    intro v
    change _ ≤ FractionalIdeal.count K v (idealOfOrders f : NFFractionalIdeal K)
    rw [idealOfOrders_count f hf]
    exact (Int.toNat_of_nonneg (hI v)).ge
  · rw [fractionalIdeal_le_iff_counts I.ne_zero (ideal J).ne_zero]
    intro v
    change FractionalIdeal.count K v (idealOfOrders f : NFFractionalIdeal K) ≤ _
    rw [idealOfOrders_count f hf]
    exact (Int.toNat_of_nonneg (hI v)).le

theorem local_approx (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K)
    (y : Kˣ) (hy : ordPrime K v y = FractionalIdeal.count K v I) :
    ∃ r : LocalIntegers v ⧸ localResidueIdeal v 1,
      ∀ z : (I : Submodule (𝓞 K) K), fractionalLocalResidueHom I hI v 1 z = r →
        v.valuation K (z.val - y) < v.valuation K y := by
  let u := algebraMap K (LocalField v) ((globalUniformizer v)^(-FractionalIdeal.count K v I) : Kˣ)
  have hu : localValuation v u = WithZero.exp (FractionalIdeal.count K v I) := by
    rw [localValuation_uniformizer, neg_neg]
  have hv : v.valuation K y = WithZero.exp (-FractionalIdeal.count K v I) := by
    rw [valuation_eq_exp_coeffOrder _ y.ne_zero,coeffOrder_unit,hy]
  let b : LocalIntegers v := ⟨u * algebraMap K (LocalField v) y,by
    change localValuation v (_ * _) ≤ 1
    rw [map_mul,hu,localValuation_algebraMap,hv,← WithZero.exp_add,add_neg_cancel,WithZero.exp_zero]⟩
  refine ⟨Ideal.Quotient.mk _ b,?_⟩
  intro z hz
  change Ideal.Quotient.mk _ (fractionalLocalMap I hI v z) = _ at hz
  rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem,mem_localResidueIdeal] at hz
  change localValuation v (u * algebraMap K (LocalField v) z.val -
    u * algebraMap K (LocalField v) y) ≤ residueThreshold 1 at hz
  rw [← mul_sub,← map_sub,map_mul,hu,localValuation_algebraMap] at hz
  rw [hv]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ WithZero.exp (FractionalIdeal.count K v I) from zero_le)
  rw [← WithZero.exp_add,add_neg_cancel]
  exact hz.trans_lt (by rw [residueThreshold,WithZero.exp_lt_exp]; decide)

theorem residue_representative (x : divisor R) :
    ∃ a : Kˣ, (a:K) ∈ (forget R x).val ∧ ∀ v : R, cls v.val a = component R v x := by
  let I := (forget R x).val
  have hn : I ≠ 0 := (forget R x).ne_zero
  by_cases hR : R.Nonempty
  · choose y hy using fun v : R => QuotientGroup.mk'_surjective _ (component R v x)
    have he (v : R) : ordPrime K v.val (y v) = FractionalIdeal.count K v.val I := by
      rw [← ordFactor_cls,hy,← exponent_component]
      rfl
    choose r hr using fun v : R => local_approx I hn v.val (y v) (he v)
    obtain ⟨z,hz⟩ := fractionalResidueTuple_surjective I hn R (fun _ => 1) r
    have hl (v : R) := hr v z (congrFun hz v)
    have hne : z.val ≠ 0 := by
      obtain ⟨v,hv⟩ := hR
      have h := hl ⟨v,hv⟩
      intro he
      rw [he,zero_sub,Valuation.map_neg] at h
      exact lt_irrefl _ h
    refine ⟨Units.mk0 z.val hne,z.property,fun v => ?_⟩
    rw [← hy]
    exact (cls_eq _ _ _).mpr (hl v)
  · obtain ⟨a,ha,haI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hn
    exact ⟨Units.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha),haI,
      fun v => (hR ⟨v.val,v.property⟩).elim⟩

theorem inverse_ideal (x : divisor R) :
    ∃ (J : IntegralContent K) (hJ : Away R J) (a : Kˣ),
      ray R J hJ * x = diagonal R a := by
  obtain ⟨a,ha,hr⟩ := residue_representative R x
  let I := (singleton K a) / forget R x
  have hI (v : FinitePrime K) : FractionalIdeal.count K v I.val =
      ordPrime K v a - exponent R x v := by
    unfold I
    rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val]
    rw [FractionalIdeal.count_mul _ _ (singleton K a).ne_zero (inv_ne_zero (forget R x).ne_zero),
      FractionalIdeal.count_inv,ordPrime_eq_count,sub_eq_add_neg]
    rfl
  obtain ⟨J,hJ⟩ := integral_of_nonneg I (fun v => by
    rw [hI,sub_nonneg,← coeffOrder_unit]
    exact ((fractionalIdeal_mem_iff_orders _ (forget R x).ne_zero _).mp ha).resolve_left a.ne_zero v)
  have h : Away R J := by
    intro v hv
    rw [← count_zero_iff,hJ,hI,exponent_component R x ⟨v,hv⟩,← hr,ordFactor_cls,sub_self]
  refine ⟨J,h,a,?_⟩
  apply divisor_ext R
  · intro v
    rw [exponent_mul,ray_exponent,hJ,hI,exponent_diagonal,sub_add_cancel]
  · intro v
    rw [map_mul,ray_component,component_diagonal,hr]
    exact one_mul (component R v x)

theorem ray_surjective (x : divisor R) :
    ∃ (I : IntegralContent K) (hI : Away R I) (a : Kˣ),
      ray R I hI = diagonal R a * x := by
  obtain ⟨I,hI,a,h⟩ := inverse_ideal R x⁻¹
  exact ⟨I,hI,a,(mul_inv_eq_iff_eq_mul).mp h⟩

def modulus : IntegralContent K :=
  ⟨∏ v ∈ R, v.asIdeal, mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun v _ => v.ne_bot))⟩

theorem modulus_eq : (modulus R).val = ⨅ v ∈ R, v.asIdeal := by
  apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
  intro v _ w _ h
  exact Ideal.isCoprime_iff_sup_eq.mpr ((v.isPrime.isMaximal v.ne_bot).coprime_of_ne (w.isPrime.isMaximal w.ne_bot)
    (fun e => h (HeightOneSpectrum.ext e)))

theorem coprime (J : IntegralContent K) (hJ : Away R J) : IsCoprime J.val (modulus R).val := by
  rw [modulus_eq]
  apply Ideal.isCoprime_biInf
  intro v hv
  rw [Ideal.isCoprime_iff_sup_eq,eq_top_iff]
  by_contra hn
  obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ (fun he => hn (le_of_eq he.symm))
  have e := (v.isPrime.isMaximal v.ne_bot).eq_of_le hP.ne_top (le_sup_right.trans h)
  exact hJ v hv (Ideal.dvd_iff_le.mpr (le_sup_left.trans (h.trans (le_of_eq e.symm))))

def residues : Finset (𝓞 K ⧸ (modulus R).val) :=
  letI : Finite (𝓞 K ⧸ (modulus R).val) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (nonZeroDivisors.ne_zero (modulus R).property)
  letI := Fintype.ofFinite (𝓞 K ⧸ (modulus R).val)
  Finset.univ.filter (fun r => ∃ u : (𝓞 K)ˣ, Ideal.Quotient.mk (modulus R).val u.val = r)

theorem residues_mem (a : 𝓞 K) :
    Ideal.Quotient.mk (modulus R).val a ∈ residues R ↔
      ∃ u : (𝓞 K)ˣ, ∀ v ∈ R, a - u.val ∈ v.asIdeal := by
  simp only [residues,Finset.mem_filter,Finset.mem_univ,true_and]
  apply exists_congr
  intro u
  rw [eq_comm,Ideal.Quotient.mk_eq_mk_iff_sub_mem,modulus_eq]
  simp only [Submodule.mem_iInf]

theorem residues_stable (u : (𝓞 K)ˣ) (a : 𝓞 K) (ha : Ideal.Quotient.mk (modulus R).val a ∈ residues R) :
    Ideal.Quotient.mk (modulus R).val (u.val*a) ∈ residues R := by
  obtain ⟨b,hb⟩ := (residues_mem R a).mp ha
  apply (residues_mem R _).mpr
  refine ⟨u*b,fun v hv => ?_⟩
  rw [Units.val_mul,← mul_sub]
  exact v.asIdeal.mul_mem_left _ (hb v hv)

theorem residue_one (v : FinitePrime K) (a : Kˣ) (b : 𝓞 K) (h : (a : K) = algebraMap (𝓞 K) K b) :
    cls v a = 1 ↔ b - 1 ∈ v.asIdeal := by
  rw [← map_one (cls v),cls_eq,Units.val_one,map_one,h,← map_one (algebraMap (𝓞 K) K),← map_sub]
  exact v.valuation_lt_one_iff_mem (K:=K) _

theorem ray_principal (I : IntegralContent K) (hI : Away R I) :
    ray R I hI ∈ (diagonal R).range ↔
      ∃ a : 𝓞 K, Ideal.span {a} = I.val ∧ Ideal.Quotient.mk (modulus R).val a ∈ residues R := by
  constructor
  · rintro ⟨x,hx⟩
    have he : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K) = (I.val : NFFractionalIdeal K) :=
      congrArg Units.val (congrArg (forget R) hx)
    have hm : (x:K) ∈ (I.val : NFFractionalIdeal K) := by
      rw [← he]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨a,_,ha⟩ := (FractionalIdeal.mem_coeIdeal _).mp hm
    refine ⟨a,?_,(residues_mem R _).mpr ⟨1,fun v hv => ?_⟩⟩
    · apply FractionalIdeal.coeIdeal_injective (K:=K)
      change (Ideal.span {a} : NFFractionalIdeal K) = (I.val : NFFractionalIdeal K)
      rw [FractionalIdeal.coeIdeal_span_singleton,ha,he]
    · have hc := congrArg (component R ⟨v,hv⟩) hx
      exact (residue_one v x a ha.symm).mp hc
  · rintro ⟨a,ha,h⟩
    obtain ⟨u,hu⟩ := (residues_mem R a).mp h
    have hn : a ≠ 0 := by
      intro e
      rw [e,Ideal.span_singleton_eq_bot.mpr rfl] at ha
      exact nonZeroDivisors.ne_zero I.property ha.symm
    let b := (u⁻¹).val * a
    have hb : b ≠ 0 := mul_ne_zero (Units.ne_zero _) hn
    let x := Units.mk0 (algebraMap (𝓞 K) K b) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb)
    refine ⟨x,?_⟩
    apply divisor_ext R
    · intro v
      rw [exponent_diagonal,ray_exponent,ordPrime_eq_count]
      change FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰
        (algebraMap (𝓞 K) K b)) = FractionalIdeal.count K v (I.val : NFFractionalIdeal K)
      rw [← FractionalIdeal.coeIdeal_span_singleton,← ha,show Ideal.span {b} = Ideal.span {a} from
        Ideal.span_singleton_eq_span_singleton.mpr ⟨u,by unfold b; rw [mul_assoc,mul_comm a,← mul_assoc,Units.inv_mul,one_mul]⟩]
    · intro v
      rw [component_diagonal,ray_component]
      apply (residue_one v.val x b rfl).mpr
      rw [show b - 1 = (u⁻¹).val * (a-u.val) by simp [b,mul_sub]]
      exact v.val.asIdeal.mul_mem_left _ (hu _ v.property)

local instance : (diagonal R).range.Normal where
  conj_mem x hx g := by rw [mul_comm g x,mul_assoc,mul_inv_cancel, mul_one]; exact hx

abbrev RayGroup := divisor R ⧸ (diagonal R).range

def rayLabel (I : IntegralContent K) : RayGroup R :=
  if h : Away R I then QuotientGroup.mk' _ (ray R I h) else 1

theorem rayLabel_eq (I : IntegralContent K) (h : Away R I) :
    rayLabel R I = QuotientGroup.mk' _ (ray R I h) := dite_eq_left h

theorem rayLabel_one : rayLabel R 1 = 1 := by
  rw [rayLabel_eq R 1 (away_one R),ray_one,map_one]

theorem rayLabel_mul (I J : IntegralContent K) (hI : Away R I) (hJ : Away R J) :
    rayLabel R (I*J) = rayLabel R I * rayLabel R J := by
  have h : Away R (I*J) := fun v hv hd => (v.prime.dvd_or_dvd hd).elim (hI v hv) (hJ v hv)
  rw [rayLabel_eq R _ h, ray_mul R I J hI hJ, map_mul, rayLabel_eq R I hI, rayLabel_eq R J hJ]

theorem label_inverse (i : RayGroup R) :
    ∃ J : IntegralContent K, Away R J ∧ rayLabel R J * i = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ i
  obtain ⟨J,hJ,a,ha⟩ := inverse_ideal R x
  refine ⟨J,hJ,?_⟩
  rw [rayLabel_eq R J hJ,← map_mul,ha]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩

theorem inverse_generator (i : RayGroup R) :
    ∃ J : IntegralContent K, IsCoprime J.val (modulus R).val ∧
      ∀ I, (Away R I ∧ rayLabel R I = i) ↔
        CubicRayGeometry.HasGenerator (modulus R) (residues R) J I := by
  obtain ⟨J,hJ,hj⟩ := label_inverse R i
  refine ⟨J,coprime R J hJ,fun I => ?_⟩
  have he (hI : Away R I) : rayLabel R I = i ↔
      CubicRayGeometry.HasGenerator (modulus R) (residues R) J I := by
    have h : Away R (J*I) := fun v hv hd => (v.prime.dvd_or_dvd hd).elim (hJ v hv) (hI v hv)
    rw [← mul_left_cancel_iff (a:=rayLabel R J),hj,← rayLabel_mul R J I hJ hI,rayLabel_eq R _ h]
    exact (QuotientGroup.eq_one_iff _).trans (ray_principal R _ h)
  refine ⟨fun h => (he h.1).mp h.2,fun h => ?_⟩
  have hI : Away R I := by
    obtain ⟨a,ha,hr⟩ := h
    obtain ⟨u,hu⟩ := (residues_mem R a).mp hr
    intro v hv hd
    have hm : a ∈ v.asIdeal := by
      have he : Ideal.span {a} ≤ v.asIdeal := by
        rw [ha]
        exact Ideal.dvd_iff_le.mp (dvd_mul_of_dvd_right hd J.val)
      exact he (Ideal.subset_span (by simp))
    have hn : u.val ∈ v.asIdeal := by
      rw [← sub_sub_cancel a u.val]
      exact v.asIdeal.sub_mem hm (hu v hv)
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hn u.isUnit)
  exact ⟨hI,(he hI).mpr h⟩

theorem rayGroup_finite : Finite (RayGroup R) :=
  Nat.finite_of_card_ne_zero (diagonal_finite R)

end SelmerRank.CubicRayClass
