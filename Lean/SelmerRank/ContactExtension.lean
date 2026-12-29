import SelmerRank.ClosedVojtaTransfer
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem primeValuation_hasExtension (v : FinitePrime F) (w : FinitePrime K)
    [w.asIdeal.LiesOver v.asIdeal] :
    (v.valuation F).HasExtension (w.valuation K) := by
  constructor
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  change v.valuation F x ≤ 1 ↔ w.valuation K (algebraMap F K x) ≤ 1
  rw [← HeightOneSpectrum.valuation_liesOver K v w]
  have he := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  exact (pow_le_one_iff_of_nonneg zero_le he.ne').symm

theorem fieldModelHit_extension {X : Scheme.{0}} {π : X ⟶ rationalBase}
    {D : X.IdealSheafData} (M : Vojta.Model π D) (x : fieldBase F ⟶ X)
    (v : FinitePrime F) (w : FinitePrime K) [w.asIdeal.LiesOver v.asIdeal]
    (h : fieldModelHit M x v) :
    fieldModelHit M (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ x) w := by
  let := primeValuation_hasExtension v w
  let f := algebraMap (PrimeValuationRing v) (PrimeValuationRing w)
  obtain ⟨s,hs,hB⟩ := h
  refine ⟨Spec.map (CommRingCat.ofHom f) ≫ s, ?_, ?_⟩
  · rw [← Category.assoc, localGraphGeneric, ← Spec.map_comp]
    have hsq : CommRingCat.ofHom f ≫ CommRingCat.ofHom ((w.valuation K).valuationSubring.subtype) =
        CommRingCat.ofHom ((v.valuation F).valuationSubring.subtype) ≫
          CommRingCat.ofHom (algebraMap F K) := by
      ext a
      rfl
    rw [hsq,Spec.map_comp,Category.assoc,← localGraphGeneric,hs,Category.assoc]
  · change s (PrimeSpectrum.comap f (IsLocalRing.closedPoint (PrimeValuationRing w))) ∈ _
    rwa [IsLocalRing.comap_closedPoint]

/-- Contraction of a finite prime along a number-field extension. -/
def underPrime (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] (w : FinitePrime K) : FinitePrime F :=
  ⟨w.asIdeal.under (𝓞 F),inferInstance,Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩

instance (w : FinitePrime K) : w.asIdeal.LiesOver (underPrime F w).asIdeal :=
  Ideal.over_under _

theorem underPrime_eq (v : FinitePrime F) (w : FinitePrime K)
    [w.asIdeal.LiesOver v.asIdeal] : underPrime F w = v := by
  apply HeightOneSpectrum.asIdeal_injective
  exact (w.asIdeal.over_def v.asIdeal).symm

/-- The ideal fiber and the fiber of the contraction map have the same points. -/
def primeFiberEquiv (v : FinitePrime F) :
    {w : FinitePrime K // underPrime F w = v} ≃ v.asIdeal.primesOver (𝓞 K) where
  toFun w := ⟨w.val.asIdeal, w.val.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal w.property).symm⟩⟩
  invFun w :=
    letI : w.val.IsPrime := w.property.1
    letI : w.val.LiesOver v.asIdeal := w.property.2
    let p : FinitePrime K := ⟨w.val,inferInstance,Ideal.ne_bot_of_mem_primesOver v.ne_bot w.property⟩
    ⟨p,underPrime_eq v p⟩
  left_inv _ := Subtype.ext (HeightOneSpectrum.asIdeal_injective rfl)
  right_inv _ := Subtype.ext rfl

theorem primeFiber_finite (v : FinitePrime F) :
    Finite {w : FinitePrime K // underPrime F w = v} := by
  let := v.isPrime.isMaximal v.ne_bot
  let h := IsDedekindDomain.coe_primesOverFinset v.ne_bot (𝓞 K)
  have hfin : Finite (v.asIdeal.primesOver (𝓞 K)) := (h ▸ (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K)).finite_toSet).to_subtype
  exact Finite.of_equiv _ (primeFiberEquiv v).symm

def primesAbove (v : FinitePrime F) : Finset (FinitePrime K) :=
  let := primeFiber_finite (K := K) v
  (Set.toFinite {w : FinitePrime K | underPrime F w = v}).toFinset

@[simp] theorem mem_primesAbove (v : FinitePrime F) (w : FinitePrime K) :
    w ∈ primesAbove v ↔ underPrime F w = v := by
  unfold primesAbove
  exact Set.Finite.mem_toFinset _

theorem primeNorm_liesOver (v : FinitePrime F) (w : FinitePrime K)
    [w.asIdeal.LiesOver v.asIdeal] :
    primeNorm v ^ w.asIdeal.inertiaDeg (𝓞 F) = primeNorm w := by
  unfold primeNorm
  exact_mod_cast Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal

theorem sum_ramification_inertia_primes (v : FinitePrime F) :
    ∑ w ∈ (primesAbove v : Finset (FinitePrime K)),
      w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) =
      Module.finrank F K := by
  let := v.isPrime.isMaximal v.ne_bot
  let := primeFiber_finite (K := K) v
  let := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 K))
  have h := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 K) v.asIdeal
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K] at h
  rw [← Finset.sum_attach]
  let e : (primesAbove v : Finset (FinitePrime K)) ≃ v.asIdeal.primesOver (𝓞 K) :=
    (Equiv.subtypeEquivRight (fun w => mem_primesAbove v w)).trans (primeFiberEquiv v)
  rw [← h, ← Finset.univ_eq_attach]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The ramified primes are supported on the relative different. -/
def ramificationSupport (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] : Finset (FinitePrime F) :=
  let I := differentIdeal (𝓞 F) (𝓞 K)
  let V : Finset (FinitePrime K) :=
    ((UniqueFactorizationMonoid.normalizedFactors I).toFinset.filterMap
      (fun p => if hp : p.IsPrime ∧ p ≠ ⊥ then some (⟨p,hp.1,hp.2⟩ : FinitePrime K) else none)
      (by intro a b p ha hb; split at ha <;> split at hb <;> simp_all; exact congrArg HeightOneSpectrum.asIdeal (ha.trans hb.symm)))
  V.image (underPrime F)

theorem ramificationIdx_eq_one_outside (w : FinitePrime K)
    (h : underPrime F w ∉ ramificationSupport F K) :
    w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have hd : ¬ w.asIdeal ∣ differentIdeal (𝓞 F) (𝓞 K) := by
    intro hv
    apply h
    unfold ramificationSupport
    apply Finset.mem_image.mpr
    refine ⟨w,?_,rfl⟩
    rw [Finset.mem_filterMap]
    refine ⟨w.asIdeal,?_,?_⟩
    · rw [Multiset.mem_toFinset,Ideal.mem_normalizedFactors_iff differentIdeal_ne_bot]
      exact ⟨w.isPrime,Ideal.dvd_iff_le.mp hv⟩
    · rw [dite_eq_left ⟨w.isPrime,w.ne_bot⟩]
  let := (not_dvd_differentIdeal_iff (A := 𝓞 F)).mp hd
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem log_primeNorm_fiber (v : FinitePrime F) (hv : v ∉ ramificationSupport F K) :
    ∑ w ∈ (primesAbove (K := K) v), Real.log (primeNorm w) =
      (Module.finrank F K:ℝ)*Real.log (primeNorm v) := by
  have h := sum_ramification_inertia_primes (K := K) v
  calc
    _ = ∑ w ∈ (primesAbove (K := K) v),
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F):ℕ):ℝ) *
          Real.log (primeNorm v) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hbase := (mem_primesAbove v w).mp hw
      let : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hbase).symm⟩
      have he := ramificationIdx_eq_one_outside (F := F) w (hbase ▸ hv)
      rw [← primeNorm_liesOver v w,Real.log_pow,he,one_mul]
    _ = _ := by rw [← Finset.sum_mul,← Nat.cast_sum,h]

theorem primesAbove_disjoint {v v' : FinitePrime F} (hne : v ≠ v') :
    Disjoint (primesAbove (K := K) v) (primesAbove (K := K) v') := by
  apply Finset.disjoint_left.mpr
  intro w h h'
  exact hne (((mem_primesAbove v w).mp h).symm.trans ((mem_primesAbove v' w).mp h'))

/-- The only additive loss is at the primes below the relative different.
Both contact sums use the actual valuation-ring local extensions. -/
theorem relativeContactBound_of_finite {X : Scheme.{0}} {π : X ⟶ rationalBase}
    {D : X.IdealSheafData} (M : Vojta.Model π D) (x : fieldBase F ⟶ X)
    (hfin : {v : FinitePrime F | fieldModelHit M x v}.Finite)
    (hfin' : {w : FinitePrime K |
      fieldModelHit M (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ x) w}.Finite) :
    (Module.finrank F K:ℝ)*fieldModelCount M x ≤
      fieldModelCount M (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ x) +
      (Module.finrank F K:ℝ)*∑ v ∈ ramificationSupport F K, Real.log (primeNorm v) := by
  let S := hfin.toFinset
  let T := hfin'.toFinset
  let B := ramificationSupport F K
  let deg := (Module.finrank F K:ℝ)
  let f : FinitePrime F → ℝ := fun v => Real.log (primeNorm v)
  let g : FinitePrime K → ℝ := fun w => Real.log (primeNorm w)
  have hf (v : FinitePrime F) : 0 ≤ f v := Real.log_nonneg (primeNorm_one_le v)
  have hg (w : FinitePrime K) : 0 ≤ g w := Real.log_nonneg (primeNorm_one_le w)
  have h₁ : fieldModelCount M x = ∑ v ∈ S, f v := by
    unfold fieldModelCount
    rw [finsum_eq_sum_of_support_subset _ (s := S) (by
      intro v hv
      by_contra hn
      apply hv
      exact ite_eq_right (fun h => hn (hfin.mem_toFinset.mpr h)))]
    exact Finset.sum_congr rfl fun v hv => ite_eq_left (hfin.mem_toFinset.mp hv)
  have h₂ : fieldModelCount M (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ x) =
      ∑ w ∈ T, g w := by
    unfold fieldModelCount
    rw [finsum_eq_sum_of_support_subset _ (s := T) (by
      intro w hw
      by_contra hn
      apply hw
      exact ite_eq_right (fun h => hn (hfin'.mem_toFinset.mpr h)))]
    exact Finset.sum_congr rfl fun w hw => ite_eq_left (hfin'.mem_toFinset.mp hw)
  have hsub : (S \ B).biUnion (primesAbove (K := K)) ⊆ T := by
    intro w hw
    obtain ⟨v,hv,hw'⟩ := Finset.mem_biUnion.mp hw
    have hbase := (mem_primesAbove v w).mp hw'
    let : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hbase).symm⟩
    exact hfin'.mem_toFinset.mpr (fieldModelHit_extension M x v w
      (hfin.mem_toFinset.mp (Finset.mem_sdiff.mp hv).1))
  have hgood : deg * (∑ v ∈ S \ B, f v) ≤ ∑ w ∈ T, g w := by
    calc
      _ = ∑ v ∈ S \ B, ∑ w ∈ primesAbove v, g w := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        exact (log_primeNorm_fiber v (Finset.mem_sdiff.mp hv).2).symm
      _ = ∑ w ∈ (S \ B).biUnion (primesAbove (K := K)), g w := by
        rw [Finset.sum_biUnion]
        intro v hv v' hv' hne
        exact primesAbove_disjoint hne
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hg w)
  have hbad : deg*(∑ v ∈ S ∩ B, f v) ≤ deg*(∑ v ∈ B, f v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right (fun v _ _ => hf v)) (by positivity)
  have hsum := Finset.sum_sdiff (s₁ := S ∩ B) (s₂ := S) (f := f) Finset.inter_subset_left
  have he : S \ (S ∩ B) = S \ B := by
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he] at hsum
  rw [h₁,h₂]
  change deg * (∑ v ∈ S, f v) ≤ (∑ w ∈ T, g w) + deg * (∑ v ∈ B, f v)
  rw [← hsum,mul_add]
  linarith only [hgood,hbad]

def ContactFinite : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : Scheme.{0}} {π : X ⟶ rationalBase}
    {D : X.IdealSheafData} (M : Vojta.Model π D) (x : fieldBase F ⟶ X),
    x (IsLocalRing.closedPoint F) ∉ Set.range D.subschemeι →
    {v : FinitePrime F | fieldModelHit M x v}.Finite

omit [Algebra F K] [NumberField F] [Field F] in
theorem relativeContactBound_of_contactFinite (hf : ContactFinite) : RelativeContactBound K := by
  intro X π D M E
  refine ⟨(Module.finrank E K:ℝ)*∑ v ∈ ramificationSupport E K, Real.log (primeNorm v),?_⟩
  intro x hx
  have h := hf M (extendFieldPoint E x) (by rwa [extendFieldPoint_support])
  exact relativeContactBound_of_finite M x (hf M x hx) h

end SelmerRank
