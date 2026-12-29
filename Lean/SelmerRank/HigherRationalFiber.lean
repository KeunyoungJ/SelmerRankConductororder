import SelmerRank.HigherInverseTransport
import SelmerRank.HigherCocycleCount
import SelmerRank.HigherClearedRecord
import SelmerRank.HigherGoodPlace
import SelmerRank.GeometricTwoPowers

/-! Rational orbit counts on a regular invariant fiber. The support of
the cleared discriminant controls the places of possible ramification. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherLocalModels HomogeneousDiscriminant

variable {K : Type} [Field K] [NumberField K]
    (hR : ReductionLawInput K) (hI : LocalInertiaCriterion K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    {m : ℕ} {G₀ G V₀ V : Type} [Group G₀] [Group G] [MulAction G₀ V₀] [MulAction G V]

include hR hI hf in
theorem rational_fiber_bound (hm : 0 < m) (hm' : m ≤ 5) (M : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (W : WeierstrassCurve K) [W.IsElliptic] [Finite (GeometricTorsion W m)],
      Nat.card (GeometricTorsion W m) ≤ M →
      ∀ (D : TranslationData W m G₀ G V₀ V), Function.Injective D.base →
      (∀ s, (∀ σ, D.γ σ s = s) → s ∈ Set.range D.j) →
      ∀ (S : Finset (FinitePrime K)) (Z : ℝ), primeSetNorm S ≤ Z →
      (∀ v ∉ S, (m:𝓞 K) ∉ v.asIdeal ∧ GoodAt v W) →
      ∀ {X : Type} (x : X → V₀), (∀ u v, x v ∈ MulAction.orbit G₀ (x u) → u = v) →
      (∀ u, ∃ c t, Transporter D c (x u) t) →
      (∀ u c t, Transporter D c (x u) t → ∀ v ∉ S, LocalKummerCondition W (finitePlaceEmbedding v) c) →
      Finite X ∧ (Nat.card X:ℝ) ≤ A * Z^ε := by
  obtain ⟨A,hA,h⟩ := cocycle_count hR hI C hf hm hm' M ε he
  refine ⟨A,hA,fun W _ _ hM D hb hfix S Z hZ hg X x hx ht hl => ?_⟩
  choose c t hct using ht
  refine h W hM S Z hZ hg c (fun u v e => hx u v ?_) (fun u => hl u _ _ (hct u))
  exact transporter_same D (hct u) (e ▸ hct v) hb hfix

theorem support_norm (d : 𝓞 K) :
    primeSetNorm (coeffSupport (d:K)) ≤ orderProduct (fun v => coeffOrder v (d:K)) := by
  rw [orderProduct_eq_prod _ (coeffSupport (d:K)) (fun v hv =>
    not_not.mp (fun h => hv ((mem_coeffSupport (d:K) v).mpr h)))]
  unfold primeSetNorm
  apply Finset.prod_le_prod₀ (fun v _ => (primeNorm_pos v).le)
  intro v hv
  have hne := (mem_coeffSupport (d:K) v).mp hv
  have hν : 0 ≤ coeffOrder v (d:K) := globalInteger_coeffOrder_nonneg v d
  simpa only [zpow_one] using
    (zpow_le_zpow_right₀ (primeNorm_one_le v) (show (1:ℤ) ≤ coeffOrder v (d:K) by omega))

theorem cleared_good {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (z : Fin (n+1) → 𝓞 K) (hz : D.eval z ≠ 0)
    (p : Pair K) (hp : pairClass (I.pairOfVector z hz) = pairClass p)
    (v : FinitePrime K) (hv : v ∉ coeffSupport (algebraMap (𝓞 K) K (D.eval z))) : GoodAt v (shortCurve p) := by
  have h := not_not.mp (fun h => hv ((mem_coeffSupport (algebraMap (𝓞 K) K (D.eval z)) v).mpr h))
  rw [I.pairOfVector_discOrder z hz v] at h
  have h₁ := I.pairOfVector_content_nonneg z hz v
  have h₂ := primitiveDisc_nonneg v (pairClass (I.pairOfVector z hz))
  have h₃ : primitiveDisc v (pairClass p) = 0 := by rw [←hp]; omega
  exact (goodAt_out_iff v p).mp (goodAt_of_primitiveDisc_zero v (pairClass p) h₃)


section Four
open QuadricWeilGroup WeilPairAdmissible
attribute [local instance] QuadricAdelicAction.action
local instance fiberChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hR hI hf in
theorem rational_count_four
    (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : Pair K) (S : Finset (FinitePrime K)) (Z : ℝ), primeSetNorm S ≤ Z →
      (∀ v ∉ S, (4:𝓞 K) ∉ v.asIdeal ∧ GoodAt v (shortCurve p)) →
      ∀ {X : Type} (x : X → Fin 20 → K),
        (∀ u v, x v ∈ MulAction.orbit (GroupFour K) (x u) → u = v) →
        (∀ u, invFour (x u) 0 = p.val.1 ∧ invFour (x u) 1 = p.val.2) →
        (∀ u v, v ∉ S → solubleFour (model (x u) v)) →
        Finite X ∧ (Nat.card X:ℝ) ≤ A * Z^ε := by
  obtain ⟨A,hA,h⟩ := rational_fiber_bound (G₀:=GroupFour K)
    (G:=GroupFour (AlgebraicClosure K)) (V₀:=Fin 20 → K) (V:=Fin 20 → AlgebraicClosure K)
    hR hI C hf (m:=4) (by decide) (by decide) 16 ε he
  refine ⟨A,hA,fun p S Z hZ hg X x hx hp hs => ?_⟩
  let W := shortCurve p
  let : Finite (GeometricTorsion W 4) := geometricTwoPower_finite W 2
  have hM : Nat.card (GeometricTorsion W 4) ≤ 16 := geometricTwoPower_card_le W 2
  refine h W hM (actualTranslationFour W) translation_base_injective
    (translation_four_fixed _ (quadricTranslations W)) S Z hZ hg x hx
    (fun u => quadric_inverse_invariants W _ (hp u).1 (hp u).2) (fun u c t ht v hv =>
      quadric_inverse_local W (finitePlaceEmbedding v) c _ t ht (hs u v hv))

end Four

section Five
open PfaffianWeilGroup WeilPairAdmissible
attribute [local instance] PfaffianAdelicAction.action
local instance fiberCharFive (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hR hI hf in
theorem rational_count_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : Pair K) (S : Finset (FinitePrime K)) (Z : ℝ), primeSetNorm S ≤ Z →
      (∀ v ∉ S, (5:𝓞 K) ∉ v.asIdeal ∧ GoodAt v (shortCurve p)) →
      ∀ {X : Type} (x : X → Fin 50 → K),
        (∀ u v, x v ∈ MulAction.orbit (GroupFive K) (x u) → u = v) →
        (∀ u, invFive hD N₀ (x u) 0 = p.val.1 ∧ invFive hD N₀ (x u) 1 = p.val.2) →
        (∀ u v, v ∉ S → solubleFive (model (x u) v)) →
        Finite X ∧ (Nat.card X:ℝ) ≤ A * Z^ε := by
  obtain ⟨A,hA,h⟩ := rational_fiber_bound (G₀:=GroupFive K)
    (G:=GroupFive (AlgebraicClosure K)) (V₀:=Fin 50 → K) (V:=Fin 50 → AlgebraicClosure K)
    hR hI C hf (m:=5) (by decide) (by decide) 25 ε he
  refine ⟨A,hA,fun p S Z hZ hg X x hx hp hs => ?_⟩
  let W := shortCurve p
  have hM : Nat.card (GeometricTorsion W 5) ≤ 25 := (shortFiveTorsion_card (W⁄(AlgebraicClosure K))).le
  let : Finite (GeometricTorsion W 5) := Nat.finite_of_card_ne_zero
    ((show Nat.card (GeometricTorsion W 5) = 25 from shortFiveTorsion_card (W⁄(AlgebraicClosure K))).trans_ne (by decide))
  refine h W hM (actualTranslationFive W) translation_base_injective
    (translation_five_fixed _ (pfaffianTranslations W)) S Z hZ hg x hx
    (fun u => pfaffian_inverse_invariants W hInv hD N₀ hB _ (hp u).1 (hp u).2) (fun u c t ht v hv =>
      pfaffian_inverse_local W (finitePlaceEmbedding v) c _ t ht (hs u v hv))

end Five

end SelmerRank.HigherRecord
