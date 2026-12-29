import SelmerRank.CubicShellComparison
import SelmerRank.LocalRecord
import SelmerRank.RawCentralCount
import SelmerRank.QuarticShellConductorCut
import SelmerRank.RawRecordPrecision
import SelmerRank.PrimitiveLocalRecords
import SelmerRank.QuarticNormalizedCongruence

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open NumberField Set
open scoped Classical NumberField

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]
variable (a : IntegralContent K) (v : FinitePrime K)

local notation "A" => LocalIntegers v
local notation "F" => LocalField v

/-- The local dilation removes both the fixed denominator in the cubic
invariants and the prescribed content of the short Weierstrass equation. -/
def cubicConductorScale : F := 6 * localUniformizerPow v (contentAt a v).toNat

theorem cubicConductorScale_val :
    localValuation v (cubicConductorScale a v) =
      residueThreshold (localNatOrder v 6 + (contentAt a v).toNat) := by
  rw [cubicConductorScale,map_mul,localUniformizerPow_value,
    show localValuation v (6:F) = residueThreshold (localNatOrder v 6) from
      localNatOrder_natCast_val v 6 (by decide),residueThreshold_mul]

def cubicConductorPair (x : Fin 10 → A) (p : A × A) : Prop :=
  ((ternaryCubicExplicitInvariantPair.evalA x : A) : F) = cubicConductorScale a v ^ 4 * (p.1 : F) ∧
  ((ternaryCubicExplicitInvariantPair.evalB x : A) : F) = cubicConductorScale a v ^ 6 * (p.2 : F)

theorem cubicConductorPair_delta {x : Fin 10 → A} {p : A × A}
    (h : cubicConductorPair a v x p) :
    ((ternaryCubicDeltaStarData.eval x : A) : F) = cubicConductorScale a v ^ 12 * (localDiscriminant v p : F) := by
  rw [ternaryCubicExplicitInvariantPair.eval_formula,localDiscriminant,localForm]
  change (LocalIntegers v).subtype (-16*(4*ternaryCubicExplicitInvariantPair.evalA x^3 +
    27*ternaryCubicExplicitInvariantPair.evalB x^2)) = cubicConductorScale a v ^ 12 *
      (LocalIntegers v).subtype (-16*(4*p.1^3 + 27*p.2^2))
  simp only [map_mul,map_add,map_neg,map_ofNat,map_pow]
  change -(16:F) * (4 * ((ternaryCubicExplicitInvariantPair.evalA x : A) : F)^3 + 27 * ((ternaryCubicExplicitInvariantPair.evalB x : A) : F)^2) = _
  rw [h.1,h.2]
  ring!

theorem cubicConductorPair_order {x : Fin 10 → A} {p : A × A}
    (h : cubicConductorPair a v x p) (hx : ternaryCubicDeltaStarData.eval x ≠ 0) (hp : p ∈ localGoodPair v) :
    localNatOrder v (ternaryCubicDeltaStarData.eval x) =
      12 * (localNatOrder v 6 + (contentAt a v).toNat) + localNatOrder v (localDiscriminant v p) := by
  apply residueThreshold_injective
  rw [←localNatOrder_val v _ hx,cubicConductorPair_delta a v h,map_mul,map_pow,
    cubicConductorScale_val,localNatOrder_val v _ (localDisc_nonzero v p hp.2),
    residueThreshold_pow,residueThreshold_mul]

theorem cubicConductorPair_congruent {x y : Fin 10 → A} {p q : A × A}
    (hx : cubicConductorPair a v x p) (hy : cubicConductorPair a v y q)
    (m n : ℕ) (hm : n + 6 * (localNatOrder v 6 + (contentAt a v).toNat) ≤ m)
    (he : localVectorCongruent v x y m) :
    localPairCongruent v n p q := by
  let d := localNatOrder v 6 + (contentAt a v).toNat
  have hv : (fun i => Ideal.Quotient.mk (localResidueIdeal v m) (x i)) =
      fun i => Ideal.Quotient.mk (localResidueIdeal v m) (y i) :=
    funext fun i => Ideal.Quotient.eq.mpr (he i)
  have h₁ : ternaryCubicExplicitInvariantPair.evalA x - ternaryCubicExplicitInvariantPair.evalA y ∈ localResidueIdeal v m := by
    rw [←Ideal.Quotient.eq,ternaryCubicExplicitInvariantPair.evalA_map,ternaryCubicExplicitInvariantPair.evalA_map,hv]
  have h₂ : ternaryCubicExplicitInvariantPair.evalB x - ternaryCubicExplicitInvariantPair.evalB y ∈ localResidueIdeal v m := by
    rw [←Ideal.Quotient.eq,ternaryCubicExplicitInvariantPair.evalB_map,ternaryCubicExplicitInvariantPair.evalB_map,hv]
  change localValuation v (((ternaryCubicExplicitInvariantPair.evalA x : A) : F) -
    ((ternaryCubicExplicitInvariantPair.evalA y : A) : F)) ≤ residueThreshold m at h₁
  rw [hx.1,hy.1,←mul_sub,map_mul,map_pow,
    cubicConductorScale_val,residueThreshold_pow] at h₁
  change localValuation v (((ternaryCubicExplicitInvariantPair.evalB x : A) : F) -
    ((ternaryCubicExplicitInvariantPair.evalB y : A) : F)) ≤ residueThreshold m at h₂
  rw [hx.2,hy.2,←mul_sub,map_mul,map_pow,
    cubicConductorScale_val,residueThreshold_pow] at h₂
  constructor
  · rw [mem_localResidueIdeal,←mul_le_mul_iff_right₀
      (show 0 < residueThreshold (4*d) from WithZero.exp_pos),residueThreshold_mul]
    exact h₁.trans (residueThreshold_antitone (by unfold d; omega))
  · rw [mem_localResidueIdeal,←mul_le_mul_iff_right₀
      (show 0 < residueThreshold (6*d) from WithZero.exp_pos),residueThreshold_mul]
    exact h₂.trans (residueThreshold_antitone (by unfold d; omega))

theorem cubicConductorPair_exists (x : Fin 10 → A)
    (hx : ternaryCubicDeltaStarData.eval x ≠ 0) (hc : cubicVectorContent v a x) :
    ∃ p ∈ localGoodPair v, cubicConductorPair a v x p := by
  let d := localNatOrder v 6 + (contentAt a v).toNat
  let z := cubicConductorScale a v
  have hz : localValuation v z = residueThreshold d := cubicConductorScale_val a v
  have hn : z ≠ 0 := fun h => by rw [h,map_zero] at hz; exact WithZero.exp_ne_zero hz.symm
  have hex (b : A) (i : ℕ) (hb : b ∈ localResidueIdeal v (i*d)) :
      ∃ u : A, (b:F) = z^i*(u:F) := by
    have h : (b:F)/z^i ∈ LocalIntegers v := by
      change localValuation v ((b:F)/z^i) ≤ 1
      rw [map_div₀,map_pow,hz,residueThreshold_pow,
        div_le_iff₀ (show 0 < residueThreshold (i*d) from WithZero.exp_pos),one_mul]
      exact hb
    exact ⟨⟨_,h⟩,(mul_div_cancel₀ _ (pow_ne_zero i hn)).symm⟩
  obtain ⟨u,hu⟩ := hex _ 4 hc.1.1
  obtain ⟨w,hw⟩ := hex _ 6 hc.1.2
  let p := (u,w)
  have hp : cubicConductorPair a v x p := ⟨hu,hw⟩
  refine ⟨p,⟨?_,?_⟩,hp⟩
  · apply not_and_or.mp
    rintro ⟨h₁,h₂⟩
    apply hc.2
    constructor
    · rw [mem_localResidueIdeal,hu,map_mul,map_pow,hz,residueThreshold_pow,
        Nat.mul_add _ d 1,Nat.mul_one,←residueThreshold_mul _ _]
      exact mul_le_mul' le_rfl h₁
    · rw [mem_localResidueIdeal,hw,map_mul,map_pow,hz,residueThreshold_pow,
        Nat.mul_add _ d 1,Nat.mul_one,←residueThreshold_mul _ _]
      exact mul_le_mul' le_rfl h₂
  · intro hh
    have he := cubicConductorPair_delta a v hp
    rw [localDiscriminant,hh,mul_zero,ZeroMemClass.coe_zero,mul_zero] at he
    exact hx (Subtype.ext he)

theorem cubicConductorPair_low (hC : LocalConductorInput K)
    {x : Fin 10 → A} {p : A × A}
    (h : cubicConductorPair a v x p) (hx : ternaryCubicDeltaStarData.eval x ≠ 0)
    (hp : p ∈ localGoodPair v) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hν : localNatOrder v (ternaryCubicDeltaStarData.eval x) ≤ 1) :
    localQuotientOrder hC v p = 0 := by
  have he := cubicConductorPair_order a v h hx hp
  have hd : localNatOrder v (localDiscriminant v p) = localNatOrder v (localForm v p) := by
    obtain ⟨_,_,h16⟩ := tameInvariant_unit v hv
    apply residueThreshold_injective
    rw [←localNatOrder_val v _ hp.2,←localNatOrder_val v _ (localDisc_nonzero v p hp.2)]
    change localValuation v (-(16:F) * (localForm v p:F)) = _
    rw [map_mul,h16,one_mul]
  rw [localQuotientOrder,localConductor_tame_primitive hC v p hv hp.1 hp.2,localResidueIdeal_iff]
  split_ifs <;> omega

abbrev CubicConductorLabel (v : FinitePrime K) (c : ℕ) :=
  Σ j : ℕ, Fin 10 → LocalIntegers v ⧸ localResidueIdeal v (c*(1+j))

def cubicConductorLabel (v : FinitePrime K) (c : ℕ) (x : Fin 10 → LocalIntegers v) :
    CubicConductorLabel v c :=
  let j := localNatOrder v (ternaryCubicDeltaStarData.eval x)
  ⟨j,localVectorResidue v 10 (c*(1+j)) x⟩

variable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC)

/-- The discriminant part of the record pays for the dilation, so this
precision works for every prescribed integral content. -/
def cubicConductorPrecision : ℕ :=
  max 6 ((wildPlaces K).sup fun w => (uniformPrimitiveConductorPrecision hC hS hP w).choose)

theorem cubicConductorPrecision_ge : 6 ≤ cubicConductorPrecision hC hS hP := le_max_left _ _

variable (c : ℕ) (hc : cubicConductorPrecision hC hS hP ≤ c)
include hc in
theorem cubicConductorLabel_data {x y : Fin 10 → A} {p q : A × A}
    (hx : ternaryCubicDeltaStarData.eval x ≠ 0) (hy : ternaryCubicDeltaStarData.eval y ≠ 0)
    (hp : p ∈ localGoodPair v) (hq : q ∈ localGoodPair v)
    (hex : cubicConductorPair a v x p) (hey : cubicConductorPair a v y q)
    (hl : cubicConductorLabel v c x = cubicConductorLabel v c y) :
    localDiscConductorData hC v p = localDiscConductorData hC v q ∧
      localPairResidue v c p = localPairResidue v c q := by
  have hν : localNatOrder v (ternaryCubicDeltaStarData.eval x) =
      localNatOrder v (ternaryCubicDeltaStarData.eval y) := congrArg Sigma.fst hl
  have hxy : localVectorCongruent v x y (c*(1+localNatOrder v (ternaryCubicDeltaStarData.eval x))) := by
    unfold cubicConductorLabel at hl
    dsimp only at hl
    rw [←hν] at hl
    have he := (Sigma.mk.inj hl).2
    exact fun i => Ideal.Quotient.eq.mp (congrFun (eq_of_heq he) i)
  have hd := cubicConductorPair_order a v hex hx hp
  have hd' := cubicConductorPair_order a v hey hy hq
  have h1 : 1 ≤ c := le_trans (by decide : 1 ≤ 6) ((cubicConductorPrecision_ge hC hS hP).trans hc)
  have hpair : localPairCongruent v c p q := by
    apply cubicConductorPair_congruent a v hex hey _ _ _ hxy
    rw [Nat.mul_add c 1,Nat.mul_one]
    apply Nat.add_le_add_left
    exact (show 6 * (localNatOrder v 6 + (contentAt a v).toNat) ≤
      localNatOrder v (ternaryCubicDeltaStarData.eval x) by omega).trans
        (Nat.le_mul_of_pos_left _ h1)
  refine ⟨Prod.ext ?_ ?_,(localPairCongruent_iff v c p q).mp hpair⟩
  · exact Nat.add_left_cancel (hd.symm.trans (hν.trans hd'))
  · by_cases hv : v ∈ wildPlaces K
    · have hle := (Finset.le_sup (f:=fun w => (uniformPrimitiveConductorPrecision hC hS hP w).choose)
        hv).trans ((le_max_right 6 _).trans hc)
      exact (uniformPrimitiveConductorPrecision hC hS hP v).choose_spec p q hp.1 hq.1 hp.2 hq.2
        (localPairCongruent_mono hle hpair)
    · exact primitive_tame_conductor_precision hC v (by simpa using hv) p q hp.1 hq.1 hp.2 hq.2
        (localPairCongruent_mono h1 hpair)


def cubicConductorLabelRealizes (l : CubicConductorLabel v c) (p : A × A) : Prop :=
  ∃ x : Fin 10 → A, ternaryCubicDeltaStarData.eval x ≠ 0 ∧ p ∈ localGoodPair v ∧
    cubicConductorPair a v x p ∧ cubicConductorLabel v c x = l

/-- Only the residue and the two local orders of this representative are used. -/
def cubicConductorRepresentative (l : CubicConductorLabel v c) : A × A :=
  if h : ∃ p, cubicConductorLabelRealizes a v c l p then h.choose else 0

def cubicConductorData (l : CubicConductorLabel v c) : ℕ × ℕ :=
  localDiscConductorData hC v (cubicConductorRepresentative a v c l)

def cubicConductorResidue (l : CubicConductorLabel v c) : LocalResiduePair v c :=
  localPairResidue v c (cubicConductorRepresentative a v c l)

def cubicConductorOrder (l : CubicConductorLabel v c) : ℕ :=
  (cubicConductorData a v hC c l).1 - (cubicConductorData a v hC c l).2

def cubicConductorNorm (l : CubicBodyLabels K c) : ℝ :=
  ∏ w : l.1, primeNorm w.val ^ cubicConductorOrder a w.val hC c (l.2 w)

def cubicConductorParameter (X : ℝ) (l : CubicBodyLabels K c) : ℝ :=
  (excessNorm a)^12 * (X * cubicConductorNorm a hC c l)

include hc in
theorem cubicConductorData_eq {x : Fin 10 → A} {p : A × A}
    (hx : ternaryCubicDeltaStarData.eval x ≠ 0)
    (hp : p ∈ localGoodPair v) (he : cubicConductorPair a v x p) :
    cubicConductorData a v hC c (cubicConductorLabel v c x) = localDiscConductorData hC v p ∧
    cubicConductorResidue a v c (cubicConductorLabel v c x) = localPairResidue v c p := by
  have h : ∃ p, cubicConductorLabelRealizes a v c (cubicConductorLabel v c x) p :=
    ⟨p,x,hx,hp,he,rfl⟩
  unfold cubicConductorData cubicConductorResidue
  rw [cubicConductorRepresentative,dite_eq_left h]
  obtain ⟨y,hy,hq,hey,hl⟩ := h.choose_spec
  exact cubicConductorLabel_data a v hC hS hP c hc hy hx hq hp hey he hl

include hc in
theorem cubicConductorNorm_selected (y : AdelicVectors K 10) (J : Finset (FinitePrime K))
    (p : FiniteLocalSpace K)
    (h : ∀ w ∈ J, ternaryCubicDeltaStarData.eval (y w) ≠ 0 ∧ p w ∈ localGoodPair w ∧
      cubicConductorPair a w (y w) (p w)) :
    cubicConductorNorm a hC c (cubicBodyLabels c y J) =
      ∏ w ∈ J, primeNorm w ^ localQuotientOrder hC w (p w) := by
  rw [←Finset.prod_attach J (fun w => primeNorm w ^ localQuotientOrder hC w (p w))]
  change (∏ w : J, primeNorm w.val ^ cubicConductorOrder a w.val hC c
    (cubicConductorLabel w.val c (y w.val))) = _
  apply Finset.prod_congr rfl
  intro w _
  obtain ⟨hn,hp,he⟩ := h w.val w.property
  rw [cubicConductorOrder,(cubicConductorData_eq a w.val hC hS hP c hc hn hp he).1]
  rfl

include hc in
theorem cubicBodyLabels_data {y z : AdelicVectors K 10} (J : Finset (FinitePrime K))
    {p q : FiniteLocalSpace K}
    (hy : ∀ w ∈ J, ternaryCubicDeltaStarData.eval (y w) ≠ 0 ∧ p w ∈ localGoodPair w ∧
      cubicConductorPair a w (y w) (p w))
    (hz : ∀ w ∈ J, ternaryCubicDeltaStarData.eval (z w) ≠ 0 ∧ q w ∈ localGoodPair w ∧
      cubicConductorPair a w (z w) (q w))
    (hl : cubicBodyLabels c y J = cubicBodyLabels c z J) :
    ∀ w ∈ J, localDiscConductorData hC w (p w) = localDiscConductorData hC w (q w) ∧
      localPairResidue w c (p w) = localPairResidue w c (q w) := by
  intro w hw
  obtain ⟨hn,hp,he⟩ := hy w hw
  obtain ⟨hn',hq,he'⟩ := hz w hw
  exact cubicConductorLabel_data a w hC hS hP c hc hn hn' hp hq he he'
    (congrFun (eq_of_heq (Sigma.mk.inj hl).2) ⟨w,hw⟩)

theorem cubicConductorPair_rational (hInv : FisherCubicDiscriminantInvariant v)
    (q : CubicAdelicClass K) (x : CubicBodyPoint q)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K)) :
    cubicConductorPair a v (cubicBodyVector q x v)
      (quarticExactContentLocalPair a (cubicNormalizedPair x.val hd) ha v) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let p := cubicNormalizedPair x.val hd
  let y := cubicBodyVector q x v
  let r := quarticExactContentLocalPair a p ha v
  let z := localUniformizerPow v (contentAt a v).toNat
  have hz : z ≠ 0 := localUniformizerPow_nonzero v _
  have he := congrFun (quarticNormalizeFinitePair_rational a p ha) v
  change quarticPairDilation v z⁻¹ (quarticPairCompletion p v) = quarticIntegralPairCast v r at he
  rw [quarticPairDilation_apply] at he
  have hr₁ : z⁻¹ ^ 4 * algebraMap K F p.val.1 = (r.1:F) := congrFun he 0
  have hr₂ : z⁻¹ ^ 6 * algebraMap K F p.val.2 = (r.2:F) := congrFun he 1
  obtain ⟨hA,hB⟩ := cubicBodyVector_invariants q x v hInv
  have h₁ : (LocalIntegers v).subtype (ternaryCubicExplicitInvariantPair.evalA y) =
      algebraMap K F (ternaryCubicExplicitInvariantPair.evalA x.val.coordinates) := by
    rw [ternaryCubicExplicitInvariantPair.evalA_map,←hA,cubicLocalVectorModel,
      TernaryCubic.coordinates_ofCoordinates]
    rfl
  have h₂ : (LocalIntegers v).subtype (ternaryCubicExplicitInvariantPair.evalB y) =
      algebraMap K F (ternaryCubicExplicitInvariantPair.evalB x.val.coordinates) := by
    rw [ternaryCubicExplicitInvariantPair.evalB_map,←hB,cubicLocalVectorModel,
      TernaryCubic.coordinates_ofCoordinates]
    rfl
  constructor
  · change (LocalIntegers v).subtype (ternaryCubicExplicitInvariantPair.evalA y) =
      (6*z)^4 * (r.1:F)
    rw [h₁,←hr₁]
    simp only [p,cubicNormalizedPair,map_div₀,map_pow,map_ofNat]
    field_simp
  · change (LocalIntegers v).subtype (ternaryCubicExplicitInvariantPair.evalB y) =
      (6*z)^6 * (r.2:F)
    rw [h₂,←hr₂]
    simp only [p,cubicNormalizedPair,map_div₀,map_pow,map_ofNat]
    field_simp

theorem cubicConductorPair_exact_data (p : Pair K)
    (ha : contentIdeal p = (a.val : NFFractionalIdeal K)) :
    localDiscConductorData hC v (quarticExactContentLocalPair a p ha v) =
      ((primitiveDisc v (pairClass p)).toNat,(actualConductorData hC).exponent (pairClass p) v) := by
  have hp : contentOrder v (normalizedAt a v p) = 0 := by
    rw [excess_content_order a 1 p v (by simpa using ha),contentAt]
    simp [FractionalIdeal.count_one]
  unfold quarticExactContentLocalPair prescribedLocalPair
  rw [localDiscConductorData_representative hC v _ hp,normalizedAt_class]

theorem cubicConductorPair_unselected (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S) (y : AdelicVectors K 10)
    (hy : cubicRecordGood y) (p : FiniteLocalSpace K) (hp : ∀ w, p w ∈ localGoodPair w)
    (he : ∀ w, cubicConductorPair a w (y w) (p w))
    (hv : v ∉ S ∪ ternaryCubicDeltaStarData.activePrimes S y) :
    localQuotientVector hC p v = 0 := by
  have hs : v ∉ S := fun ht => hv (Finset.mem_union_left _ ht)
  have h6 : (6:𝓞 K) ∉ v.asIdeal := fun ht =>
    (quarticWeightExceptionalPlaces_outside a v (fun h => hs (hExc h))).1 (.inl ht)
  apply cubicConductorPair_low a v hC (he v) (hy.1 v) (hp v) h6
  by_contra! hν
  exact hv (Finset.mem_union_right _ ((ternaryCubicDeltaStarData.activePrimes_mem S y hy.2 v).mpr
    ⟨(localResidueIdeal_iff v 2 _).mpr (.inr hν),hs⟩))

include hc in
theorem cubicConductorNorm_full (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S) (y : AdelicVectors K 10)
    (hy : cubicRecordGood y) (p : FiniteLocalSpace K) (hp : ∀ w, p w ∈ localGoodPair w)
    (he : ∀ w, cubicConductorPair a w (y w) (p w)) :
    cubicConductorNorm a hC c (cubicBodyLabels c y (S ∪ ternaryCubicDeltaStarData.activePrimes S y)) =
      orderProduct (fun w => (localQuotientVector hC p w : ℤ)) := by
  let J := S ∪ ternaryCubicDeltaStarData.activePrimes S y
  rw [cubicConductorNorm_selected a hC hS hP c hc y J p (fun w _ => ⟨hy.1 w,hp w,he w⟩),
    orderProduct_eq_prod _ J (fun w hw => by
      rw [cubicConductorPair_unselected a w hC S hExc y hy p hp he hw,Int.ofNat_zero])]
  simp only [zpow_natCast,localQuotientVector,J]

include hc in
theorem cubicConductorParameter_index (X : ℝ) (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S) (y : AdelicVectors K 10)
    (hy : cubicRecordGood y) (p : FiniteLocalSpace K) (i : PositiveSieveIndex K)
    (he : ∀ w, cubicConductorPair a w (y w) (p w)) (hi : p ∈ quotientIndexEvent hC i) :
    cubicConductorParameter a hC c X (cubicBodyLabels c y
        (S ∪ ternaryCubicDeltaStarData.activePrimes S y)) =
      (excessNorm a)^12 * (X * positiveQuotientNorm i) := by
  obtain ⟨hp,hp'⟩ := (quotientIndexEvent_iff hC i p).mp hi
  rw [cubicConductorParameter,cubicConductorNorm_full a hC hS hP c hc S hExc y hy p hp he,
    positiveQuotientNorm_orderProduct,hp']

def cubicConductorAux (X : ℝ) (p : ArchPair K) (y : AdelicVectors K 10)
    (J : Finset (FinitePrime K)) : ℝ :=
  cubicBodyAux c quarticConductorCutGraph (fun _ => 1) (cubicConductorParameter a hC c X) p y J

def cubicConductorFull (X : ℝ) (p : ArchPair K) (y : AdelicVectors K 10) : ℝ :=
  let S := quarticWeightExceptionalPlaces a
  cubicConductorAux a hC c X p y (S ∪ ternaryCubicDeltaStarData.activePrimes S y)

include hc in
theorem cubicConductorAux_rational (X : ℝ) (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S)
    (hInv : ∀ w : FinitePrime K, FisherCubicDiscriminantInvariant w)
    (q : CubicAdelicClass K) (x : CubicBodyPoint q)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K)) :
    let p := cubicNormalizedPair x.val hd
    let y := cubicBodyVector q x
    cubicConductorAux a hC c X (archPairOf p) y (S ∪ ternaryCubicDeltaStarData.activePrimes S y) =
      if ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X then 1 else 0 := by
  intro p y
  let r := quarticExactContentLocalPair a p ha
  obtain ⟨i,hi,hN⟩ := quarticExactContentLocalPair_index hC a p ha
  have h := cubicConductorParameter_index a hC hS hP c hc X S hExc y (cubicBodyVector_record q x hInv hd)
    r i (fun w => cubicConductorPair_rational a w (hInv w) q x hd ha) hi
  simp only [cubicConductorAux,cubicBodyAux,h,quarticConductorCutGraph_pair_iff hC a p ha i hN X]

include hc in
theorem cubicConductorFull_rational (X : ℝ)
    (hInv : ∀ w : FinitePrime K, FisherCubicDiscriminantInvariant w)
    (q : CubicAdelicClass K) (x : CubicBodyPoint q)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K)) :
    cubicConductorFull a hC c X (archPairOf (cubicNormalizedPair x.val hd)) (cubicBodyVector q x) =
      if ((actualConductorData hC).candidateNorm (pairClass (cubicNormalizedPair x.val hd)) : ℝ) < X
      then 1 else 0 :=
  cubicConductorAux_rational a hC hS hP c hc X _ (Finset.Subset.refl _) hInv q x hd ha

def cubicConductorRecord (l : CubicBodyLabels K c) (w : FinitePrime K) : Option (ℕ × ℕ) :=
  if hw : w ∈ l.1 then some (cubicConductorData a w hC c (l.2 ⟨w,hw⟩)) else none

theorem cubicConductorPair_selected (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S) (y : AdelicVectors K 10)
    (hy : cubicRecordGood y) (p : FiniteLocalSpace K) (hp : p v ∈ localGoodPair v)
    (he : cubicConductorPair a v (y v) (p v)) :
    v ∈ S ∪ ternaryCubicDeltaStarData.activePrimes S y ↔
      v ∈ S ∨ 2 ≤ localNatOrder v (localDiscriminant v (p v)) := by
  by_cases hv : v ∈ S
  · exact iff_of_true (Finset.mem_union_left _ hv) (.inl hv)
  obtain ⟨hsmall,ha⟩ := quarticWeightExceptionalPlaces_outside a v (fun h => hv (hExc h))
  have h6 : (6:𝓞 K) ∉ v.asIdeal := fun h => hsmall (.inl h)
  have hn : localNatOrder v 6 = 0 := by
    apply residueThreshold_injective
    rw [← show localValuation v (6:F) = residueThreshold (localNatOrder v 6) from
      localNatOrder_natCast_val v 6 (by decide)]
    have h := (v.valuation_eq_one_iff_notMem (K:=K)).mpr h6
    rw [show (6:F) = algebraMap K F (algebraMap (𝓞 K) K (6:𝓞 K)) by rw [map_ofNat,map_ofNat],
      localValuation_algebraMap,h]
    simp [residueThreshold]
  have hd := cubicConductorPair_order a v he (hy.1 v) hp
  simp only [hn,ha,Int.toNat_zero,add_zero,mul_zero,zero_add] at hd
  rw [Finset.mem_union,ternaryCubicDeltaStarData.activePrimes_mem S y hy.2,
    show y v ∈ ternaryCubicDeltaStarData.deepRegion v 2 ↔ _ from
      localResidueIdeal_iff v 2 (ternaryCubicDeltaStarData.eval (y v)),hd]
  simp [hv,hy.1 v]

include hc in
theorem cubicConductorRecord_full (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S) (y : AdelicVectors K 10)
    (hy : cubicRecordGood y) (p : FiniteLocalSpace K) (hp : ∀ w, p w ∈ localGoodPair w)
    (he : ∀ w, cubicConductorPair a w (y w) (p w)) :
    cubicConductorRecord a hC c (cubicBodyLabels c y
      (S ∪ ternaryCubicDeltaStarData.activePrimes S y)) = localRecord hC S p := by
  funext w
  have h := cubicConductorPair_selected a w S hExc y hy p (hp w) (he w)
  let J := S ∪ ternaryCubicDeltaStarData.activePrimes S y
  change (if _ : w ∈ J then some (cubicConductorData a w hC c (cubicConductorLabel w c (y w)))
    else none) = localRecord hC S p w
  by_cases hw : w ∈ J
  · rw [dite_eq_left hw,(cubicConductorData_eq a w hC hS hP c hc (hy.1 w) (hp w) (he w)).1]
    simp only [localRecord,ite_eq_left (h.mp hw),localDiscConductorData]
  · rw [dite_eq_right hw]
    simp only [localRecord,ite_eq_right (mt h.mpr hw)]

include hc in
theorem cubicConductorRecord_rational (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S)
    (hInv : ∀ w : FinitePrime K, FisherCubicDiscriminantInvariant w)
    (q : CubicAdelicClass K) (x : CubicBodyPoint q)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K)) :
    let p := cubicNormalizedPair x.val hd
    let y := cubicBodyVector q x
    cubicConductorRecord a hC c (cubicBodyLabels c y
      (S ∪ ternaryCubicDeltaStarData.activePrimes S y)) =
      localRecord hC S (classFiniteData (pairClass p)) := by
  intro p y
  let r := quarticExactContentLocalPair a p ha
  obtain ⟨i,hi,_⟩ := quarticExactContentLocalPair_index hC a p ha
  have hp := ((quotientIndexEvent_iff hC i r).mp hi).1
  rw [cubicConductorRecord_full a hC hS hP c hc S hExc y (cubicBodyVector_record q x hInv hd)
    r hp (fun w => cubicConductorPair_rational a w (hInv w) q x hd ha)]
  funext w
  rw [classRecord_eq]
  change (if w ∈ S ∨ 2 ≤ (localDiscConductorData hC w (r w)).1 then
    some (localDiscConductorData hC w (r w)) else none) = _
  have he : 2 ≤ (primitiveDisc w (pairClass p)).toNat ↔ 2 ≤ primitiveDisc w (pairClass p) := by omega
  rw [show localDiscConductorData hC w (r w) = _ from cubicConductorPair_exact_data a w hC p ha]
  simp only [he]


open QuarticPoint

/-- The exact half-open shell before any torsion exclusion. -/
def cubicConductorSample (X Z : ℝ) : Finset (Pair K) :=
  exactRawSample hC a X (2*Z) \ exactRawSample hC a X Z

theorem cubicConductorSample_mem (X Z : ℝ) (p : Pair K) :
    p ∈ cubicConductorSample a hC X Z ↔
      contentIdeal p = (a.val : NFFractionalIdeal K) ∧ quarticShellSlice a Z (archPairOf p) ∧
      ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X := by
  have e (ha : contentIdeal p = (a.val : NFFractionalIdeal K)) :
      archPairHeight (archPairOf p) / (excessNorm a)^12 = correctedHeight (pairClass p) := by
    have he := pairHeightAt_eq a 1 p (by simpa using ha)
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at he
    rw [archPairHeight_pair]
    exact he
  rw [cubicConductorSample,Finset.mem_sdiff,exactRawSample_mem,exactRawSample_mem,quarticShellSlice_iff]
  constructor
  · rintro ⟨⟨hA,hB,hu,ha,hh,hX⟩,hl⟩
    rw [e ha]
    exact ⟨ha,⟨⟨archRegular_pair p hA hB,(archUnitRegion_pair p).mpr hu⟩,
      le_of_not_gt (fun h => hl ⟨hA,hB,hu,ha,h,hX⟩),hh⟩,hX⟩
  · rintro ⟨ha,⟨⟨hr,hu⟩,hl,hh⟩,hX⟩
    rw [e ha] at hl hh
    let w : InfinitePlace K := Classical.choice inferInstance
    have hw := hr w
    simp only [archPairOf,NumberField.mixedEmbedding.normAtPlace_apply] at hw
    exact ⟨⟨InfinitePlace.pos_iff.mp hw.1,InfinitePlace.pos_iff.mp hw.2.1,
      (archUnitRegion_pair p).mp hu,ha,hh,hX⟩,
      fun h => (not_lt_of_ge hl) h.2.2.2.2.1⟩

include hc in
theorem cubicShellCutValue_conductor (X : ℝ) (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S)
    (hInv : ∀ w : FinitePrime K, FisherCubicDiscriminantInvariant w)
    (q : CubicAdelicClass K) (x : CubicBodyPoint q)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K))
    (u : CubicBodyLabels K c → ℝ) :
    let p := cubicNormalizedPair x.val hd
    let y := cubicBodyVector q x
    cubicShellCutValue S c quarticConductorCutGraph u (cubicConductorParameter a hC c X) (archPairOf p) y =
      if ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X
      then u (bodyFullLabel S c y) else 0 := by
  intro p y
  have he := cubicConductorAux_rational a hC hS hP c hc X S hExc hInv q x hd ha
  change (if ∃ z, quarticConductorCutGraph ((cubicConductorParameter a hC c X
    (bodyFullLabel S c y),archPairOf p),z) then (1:ℝ) else 0) =
      if ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X then 1 else 0 at he
  unfold cubicShellCutValue
  dsimp only
  split_ifs at he ⊢ <;> first | rfl | norm_num at he


include hc in
/-- The finite weight may test the complete selected record jointly. -/
theorem cubicShellTestMatches_conductor_weighted (X Z : ℝ) (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S)
    (hInv : ∀ w : FinitePrime K, FisherCubicDiscriminantInvariant w)
    (hs : ∀ w : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue w))
    (q : CubicAdelicClass K) (U : (FinitePrime K → Option (ℕ × ℕ)) → ℝ) :
    cubicShellTestMatches a S c quarticConductorCutGraph
      (fun l => U (cubicConductorRecord a hC c l)) (cubicConductorParameter a hC c X) q Z
      (cubicConductorSample a hC X Z)
      (fun p => U (localRecord hC S (classFiniteData (pairClass p)))) := by
  intro x hd hp hw _
  have ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K) := by
    rw [cubicBodyVector_weight hInv hs a q x hd] at hw
    split at hw
    · exact (by assumption : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K) ∧
        ∀ w, (cubicAdelicModel x.val w).HasPoint).1
    · contradiction
  have he := cubicConductorRecord_rational a hC hS hP c hc S hExc hInv q x hd ha
  change cubicConductorRecord a hC c (bodyFullLabel S c (cubicBodyVector q x)) =
    localRecord hC S (classFiniteData (pairClass (cubicNormalizedPair x.val hd))) at he
  rw [cubicShellCutValue_conductor a hC hS hP c hc X S hExc hInv q x hd ha,he,
    cubicBodyGate,dite_eq_left hd]
  simp only [cubicConductorSample_mem,ha,hp,true_and]

include hc in
theorem cubicShellTestMatches_conductor (X Z : ℝ) (S : Finset (FinitePrime K))
    (hExc : quarticWeightExceptionalPlaces a ⊆ S)
    (hInv : ∀ w : FinitePrime K, FisherCubicDiscriminantInvariant w)
    (hs : ∀ w : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue w))
    (q : CubicAdelicClass K) :
    cubicShellTestMatches a S c quarticConductorCutGraph (fun _ => 1)
      (cubicConductorParameter a hC c X) q Z (cubicConductorSample a hC X Z) (fun _ => 1) :=
  cubicShellTestMatches_conductor_weighted a hC hS hP c hc X Z S hExc hInv hs q (fun _ => 1)

end SelmerRank.CubicPoint
