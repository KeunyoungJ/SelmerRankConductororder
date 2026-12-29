import SelmerRank.CocycleFields
import SelmerRank.ConductorProduct
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
H, lem:field. Separate the local division-fiber assertion and the local-to-global
inertia criterion from the cocycle, ideal and discriminant arguments.
See `actualDivisionFiberCondition` and `localInertiaCriterion_of_restriction`.
-/

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

section Points
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : WeierstrassCurve K} {m : ℕ}

/-- Fixing the fibers over local points also fixes the fiber over zero. -/
def FixesDivisionFibers (W : WeierstrassCurve K) (m : ℕ) (σ : GaloisAut L) : Prop :=
  ∀ (Q : ExtensionGeometricPoints (L := L) W) (P : (W⁄L).toAffine.Point),
    m • Q = extensionRationalMap W P → extensionGaloisMap W σ Q = Q

theorem restriction_mem_cocyclePerm_ker (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (c : TorsionCocycle W m) (hc : LocalKummerCondition W i c)
    (σ : GaloisAut L) (hσ : FixesDivisionFibers (L := L) W m σ) :
    restriction i σ ∈ (cocyclePerm c).ker := by
  have hinj : Function.Injective (extensionPointMap W i) :=
    Affine.Point.map_injective (W' := W) i
  apply (mem_cocyclePerm_ker_iff c _).mpr
  obtain ⟨Q, ⟨P,hP⟩,hQ⟩ := hc
  constructor
  · apply hinj
    rw [hQ, hσ Q P hP, sub_self, map_zero]
  · intro T
    apply hinj
    rw [extensionPointMap_equivariant]
    apply hσ _ 0
    rw [← map_nsmul, T.property, map_zero, map_zero]

end Points

variable {K : Type} [Field K] [NumberField K]

/-- Range over the valuation subrings extending the normalized place of Kᵥ.
The criterion below passes from these inertia groups to unramifiedness. -/
abbrev AboveCompletion (v : FinitePrime K) :=
  {A : ValuationSubring (AlgebraicClosure (v.adicCompletion K)) //
    A.comap (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) =
      (Valued.v (R := v.adicCompletion K)).valuationSubring}

def LocalInertiaFixes (v : FinitePrime K) (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  ∀ (A : AboveCompletion v) (σ : A.val.inertiaSubgroup (v.adicCompletion K)),
    restriction (finitePlaceEmbedding v) σ.val.val ∈ L.fixingSubgroup

/-- Trivial action of local inertia on the extension implies unramifiedness. -/
def LocalInertiaCriterion (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L] [IsGalois K L]
    (v : FinitePrime K), LocalInertiaFixes v L → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal

/-- At exponent zero, inertia fixes division fibers for 1 ≤ m ≤ 5 prime to
the residue characteristic, including at wild places. -/
def DivisionFiberCondition (W : WildExponents K) : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ 5 → ∀ (E : IsoClass K) (v : FinitePrime K),
    (m : 𝓞 K) ∉ v.asIdeal → W.exponent E v = 0 →
    ∀ (A : AboveCompletion v) (σ : A.val.inertiaSubgroup (v.adicCompletion K)),
      FixesDivisionFibers (L := v.adicCompletion K) (shortCurve E.out) m σ.val.val

theorem localInertiaFixes_cocycleField (W : WildExponents K) (hF : DivisionFiberCondition W)
    {m : ℕ} (hm : 0 < m) (hm5 : m ≤ 5) (E : IsoClass K)
    [Finite (GeometricTorsion (shortCurve E.out) m)]
    (c : SelmerClasses (shortCurve E.out) m) (v : FinitePrime K)
    (hmv : (m : 𝓞 K) ∉ v.asIdeal) (hev : W.exponent E v = 0) :
    LocalInertiaFixes v (cocycleField c.val.out) := by
  intro A σ
  rw [cocycleField_fixingSubgroup]
  have hc := c.property.1 v
  rw [← Quotient.out_eq c.val] at hc
  exact restriction_mem_cocyclePerm_ker _ c.val.out hc _ (hF m hm hm5 E v hmv hev A σ)

/-- No Galois condition on the absolute extension is needed here. -/
theorem not_dvd_discr_of_unramified {L : Type} [Field L] [NumberField L] [Algebra K L]
    {p : ℕ} (hp : p.Prime) (hK : ¬ (p : ℤ) ∣ NumberField.discr K)
    (hu : ∀ v : FinitePrime K, (p : 𝓞 K) ∈ v.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    ¬ (p : ℤ) ∣ NumberField.discr L := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  apply (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hp').mpr
  intro P hP hmem
  let Q := P.under (𝓞 K)
  have hq : (p : 𝓞 K) ∈ Q := by
    rw [Ideal.mem_under]
    simpa using hmem
  have hne : Q ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hq
    exact hp.ne_zero (by exact_mod_cast hq)
  let v : FinitePrime K := ⟨Q, inferInstance, hne⟩
  have h₁ : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hp').mp hK Q inferInstance (by simpa using hq)
  have h₂ : Algebra.IsUnramifiedAt (𝓞 K) P := hu v hq P hP inferInstance
  exact Algebra.IsUnramifiedAt.comp Q P

theorem prime_dvd_norm_of_exponent_ne_zero (W : WildExponents K) (E : IsoClass K)
    {p : ℕ} (hp : p.Prime) (v : FinitePrime K) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (he : W.exponent E v ≠ 0) : p ∣ W.candidateNorm E := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top hp').mpr (by simpa using hv)
  have hq : p ∣ v.asIdeal.absNorm := by
    rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ)]
    simpa using dvd_pow_self p (Ideal.inertiaDeg_pos v.asIdeal ℤ).ne'
  apply hq.trans
  apply map_dvd Ideal.absNorm
  exact (dvd_pow_self _ he).trans
    (Finset.dvd_prod_of_mem (fun w : FinitePrime K => w.asIdeal ^ W.exponent E w)
      ((W.mem_support E v).mpr he))

theorem supportedDiscriminant_of_local_inertia (W : WildExponents K)
    (hF : DivisionFiberCondition W) (hI : LocalInertiaCriterion K)
    {m : ℕ} (hm : 0 < m) (hm5 : m ≤ 5) (E : IsoClass K)
    [Finite (GeometricTorsion (shortCurve E.out) m)]
    (c : SelmerClasses (shortCurve E.out) m) :
    supportedDiscriminant (m * (NumberField.discr K).natAbs * W.candidateNorm E)
      (absoluteCocycleField c.val.out) := by
  intro p hp hd
  obtain ⟨hfd,hgal⟩ := cocycleField_finite_galois c.val.out
  let L := cocycleField c.val.out
  let : NumberField L := NumberField.of_module_finite K L
  have heq : NumberField.discr L = NumberField.discr (absoluteCocycleField c.val.out).val :=
    NumberField.discr_eq_discr_of_algEquiv L ((L.restrictScalars ℚ).equivMap (absoluteEmbedding K))
  rw [← heq] at hd
  by_contra h
  rw [hp.dvd_mul, hp.dvd_mul, not_or, not_or] at h
  have hK : ¬ (p : ℤ) ∣ NumberField.discr K := by
    simpa [← Int.natAbs_dvd_natAbs] using h.1.2
  apply (not_dvd_discr_of_unramified (L := L) hp hK _) hd
  intro v hv
  have hmv : (m : 𝓞 K) ∉ v.asIdeal := by
    intro hmv
    have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff v.isPrime.ne_top hp').mpr (by simpa using hv)
    apply h.1.1
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton,
      Ideal.mem_of_liesOver v.asIdeal]
    simpa using hmv
  have hev : W.exponent E v = 0 := by
    by_contra he
    exact h.2 (prime_dvd_norm_of_exponent_ne_zero W E hp v hv he)
  exact hI L v (localInertiaFixes_cocycleField W hF hm hm5 E c v hmv hev)

theorem uniform_selmer_bounds_of_local_inertia (W : WildExponents K)
    (negative : IsoClass K → Bool) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hG : GeometricMultiplicationInput K) (hF : DivisionFiberCondition W)
    (hI : LocalInertiaCriterion K) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∀ E, Finite ((W.family negative).selmer m E)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∀ E,
          selmerSize (W.family negative) m E ≤ C₀ * (W.candidateNorm E : ℝ)^ε :=
  uniform_selmer_bounds_of_ramification W.candidateNorm negative C hf hG W.candidateNorm_pos
    (fun _ hm hm5 E c => by
      let := (hG E _ hm).2.1
      exact supportedDiscriminant_of_local_inertia W hF hI hm hm5 E c)

end SelmerRank
