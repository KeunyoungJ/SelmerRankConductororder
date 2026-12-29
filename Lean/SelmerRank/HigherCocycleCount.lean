import SelmerRank.QuarticRootFieldRamification
import SelmerRank.QuarticIntegralRecordCount
import SelmerRank.GoodDivisionFibers
import SelmerRank.FiniteGaloisActionFields

/-! Counting cocycles on a fixed curve subject only to local conditions
away from a controlled support. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem action_supported {G : Type} [Group G] [Finite G] (hI : LocalInertiaCriterion K)
    (ρ : FiniteGaloisAction K G) (S : Finset (FinitePrime K))
    (hs : ∀ v ∉ S, LocalInertiaFixes v ρ.field) :
    supportedDiscriminant ((NumberField.discr K).natAbs*(∏ v∈S,v.asIdeal.absNorm))
      ρ.absoluteField := by
  intro p hp hd
  let L := ρ.field
  obtain ⟨hfd,hgal⟩ := ρ.finite_galois
  let : NumberField L := NumberField.of_module_finite K L
  let : IsGalois K L := hgal
  have heq : NumberField.discr L=NumberField.discr ρ.absoluteField.val :=
    NumberField.discr_eq_discr_of_algEquiv L ((L.restrictScalars ℚ).equivMap (absoluteEmbedding K))
  change (p:ℤ)∣NumberField.discr ρ.absoluteField.val at hd
  rw [← heq] at hd
  by_contra h
  rw [hp.dvd_mul,not_or] at h
  have hK : ¬ (p:ℤ)∣NumberField.discr K := by simpa [← Int.natAbs_dvd_natAbs] using h.1
  apply (not_dvd_discr_of_unramified (L:=L) hp hK _) hd
  intro v hv
  have hnot : v∉S := fun hv'=>h.2 (prime_dvd_primeSetNorm_nat hp S v hv' hv)
  exact hI L v (hs v hnot)

variable {W : WeierstrassCurve K} [W.IsElliptic] {m : ℕ}
    [Finite (GeometricTorsion W m)]

def cocycleActionField (c : TorsionCocycle W m) :
    FiniteGaloisAction K (Equiv.Perm (GeometricTorsion W m)) :=
  ⟨cocyclePerm c,cocyclePerm_locallyConstant c⟩

theorem cocycle_action_inertia (hR : ReductionLawInput K) (hm : 0 < m) (hm' : m ≤ 5)
    (c : TorsionCocycle W m) (v : FinitePrime K) (hv : (m:𝓞 K) ∉ v.asIdeal)
    (hgood : GoodAt v W) (hc : LocalKummerCondition W (finitePlaceEmbedding v) c) :
    LocalInertiaFixes v (cocycleActionField c).field := by
  intro A σ
  rw [FiniteGaloisAction.fixingSubgroup]
  exact restriction_mem_cocyclePerm_ker _ c hc _
    (goodDivisionFibers_of_reductionLaw hR m hm hm' v hv W hgood A σ)


omit [W.IsElliptic] [Finite (GeometricTorsion W m)] in
theorem cocycle_count (hR : ReductionLawInput K) (hI : LocalInertiaCriterion K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hm : 0 < m) (hm' : m ≤ 5)
    (M : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (W : WeierstrassCurve K) [W.IsElliptic] [Finite (GeometricTorsion W m)],
      Nat.card (GeometricTorsion W m) ≤ M →
      ∀ (S : Finset (FinitePrime K)) (Z : ℝ), primeSetNorm S ≤ Z →
      (∀ v ∉ S, (m:𝓞 K) ∉ v.asIdeal ∧ GoodAt v W) →
      ∀ {X : Type} (c : X → TorsionCocycle W m), Function.Injective c →
        (∀ x v, v ∉ S → LocalKummerCondition W (finitePlaceEmbedding v) (c x)) →
        Finite X ∧ (Nat.card X:ℝ) ≤ A * Z^ε := by
  let B := M.factorial
  let D := (NumberField.discr K).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  obtain ⟨a,ha,hcount⟩ := bounded_field_count_epsilon C hf (Module.finrank ℚ K*B) ε he
  refine ⟨a*(B^B:ℕ)*(D:ℝ)^ε, by positivity,fun W _ _ hM S Z hZ hg X c hi hc => ?_⟩
  let ρ : X → FiniteGaloisAction K (Equiv.Perm (GeometricTorsion W m)) :=
    fun x => cocycleActionField (c x)
  have hρ : Function.Injective ρ := fun x y h => hi
    (cocyclePerm_injective (c x) (c y) (congrArg Subtype.val h))
  have hB : Nat.card (Equiv.Perm (GeometricTorsion W m)) ≤ B := by
    rw [Nat.card_perm]
    exact Nat.factorial_le hM
  let N := D*(∏ v∈S,v.asIdeal.absNorm)
  have hN : 0 < N := Nat.mul_pos hD (primeSetNorm_nat_pos S)
  have hs (x : X) : supportedDiscriminant N (ρ x).absoluteField :=
    action_supported hI _ S (fun v hv =>
      cocycle_action_inertia hR hm hm' _ v (hg v hv).1 (hg v hv).2 (hc x v hv))
  obtain ⟨encode,hencode⟩ := finiteGaloisAction_code ρ hρ N B hB hs
  obtain ⟨hfields,hbound⟩ := hcount N hN
  obtain ⟨hfin,hbound'⟩ := finite_encoded_classes hfields encode hencode
  refine ⟨hfin,?_⟩
  have hnum : (Nat.card X:ℝ) ≤ ((boundedSupport (Module.finrank ℚ K*B) N).ncard:ℝ)*(B^B:ℕ) :=
    by exact_mod_cast hbound'
  have hNZ : (N:ℝ) ≤ (D:ℝ)*Z := by
    unfold N
    rw [Nat.cast_mul,primeSetNorm_nat_cast]
    exact mul_le_mul_of_nonneg_left hZ (by positivity)
  refine hnum.trans ((mul_le_mul_of_nonneg_right hbound (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hNZ he.le) ha) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) ((primeSetNorm_pos S).le.trans hZ)]
  ring

end SelmerRank.HigherRecord
