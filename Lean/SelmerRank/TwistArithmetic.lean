import SelmerRank.FieldCount
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Basic

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace SelmerRank

variable (K : Type) [Field K] [NumberField K]

abbrev FinitePrime := HeightOneSpectrum (𝓞 K)

/-- The exceptional primes and all primes of norm at most Y. -/
def smallPrimes (Y : ℕ) : Set (FinitePrime K) :=
  {v | (6 : 𝓞 K) ∈ v.asIdeal ∨ v.asIdeal.absNorm ≤ Y}

theorem smallPrimes_finite (Y : ℕ) : (smallPrimes K Y).Finite := by
  let T := max Y (Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K))).absNorm
  apply ((Ideal.finite_setOfPred_absNorm_le T).preimage
    (HeightOneSpectrum.asIdeal_injective (R := 𝓞 K)).injOn).subset
  intro v hv
  change v.asIdeal.absNorm ≤ T
  rcases hv with hv | hv
  · apply le_trans _ (le_max_right _ _)
    apply Nat.le_of_dvd
    · change 0 < (Ideal.span ({((6 : ℕ) : 𝓞 K)} : Set (𝓞 K))).absNorm
      rw [Ideal.absNorm_span_natCast]
      positivity
    · exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hv)
  · exact hv.trans (le_max_left _ _)

/-- The group of squareclasses with even valuations outside the small primes. -/
def smallTwistSubgroup (Y : ℕ) : Subgroup (SquareClasses K) :=
  IsDedekindDomain.selmerGroup (K := K) (S := smallPrimes K Y) (n := 2)

/-- Stoll, EllipticCurves/Mathlib/SelmerGroup.lean,
finite_selmerGroup_of_numberField, at n = 2. Source pin:
3e6f71825694c8f75729b61c4f565d3355f48857.
The statement uses the Mathlib definition of the field-unit Selmer group. -/
def SquareSelmerFiniteness : Prop :=
  ∀ S : Set (FinitePrime K), S.Finite →
    Finite (IsDedekindDomain.selmerGroup (K := K) (S := S) (n := 2))

def smallTwistGroup (h : SquareSelmerFiniteness K) (Y : ℕ) : FiniteTwistGroup K :=
  ⟨smallTwistSubgroup K Y, h _ (smallPrimes_finite K Y)⟩

/-- A twist outside Γ_Y has a nontrivial mod-two valuation at a large prime away from six. -/
theorem exists_large_prime_of_not_mem (Y : ℕ) (d : SquareClasses K)
    (hd : d ∉ smallTwistSubgroup K Y) :
    ∃ v : FinitePrime K, (6 : 𝓞 K) ∉ v.asIdeal ∧ Y < v.asIdeal.absNorm ∧
      v.valuationOfNeZeroMod 2 d ≠ 1 := by
  change ¬ (∀ v : FinitePrime K, v ∉ smallPrimes K Y →
    v.valuationOfNeZeroMod 2 d = 1) at hd
  push Not at hd
  obtain ⟨v, hv, hvd⟩ := hd
  change ¬ ((6 : 𝓞 K) ∈ v.asIdeal ∨ v.asIdeal.absNorm ≤ Y) at hv
  exact ⟨v, fun h => hv (Or.inl h), lt_of_not_ge (fun h => hv (Or.inr h)), hvd⟩

/-- The normalized prime valuation. Mathlib's multiplicative integer valuation
has the opposite sign. -/
def ordPrime (v : FinitePrime K) (d : Kˣ) : ℤ :=
  - Multiplicative.toAdd (v.valuationOfNeZero d)

theorem valuation_mod_two_eq_one_iff (v : FinitePrime K) (d : Kˣ) :
    v.valuationOfNeZeroMod 2 (squareClass d) = 1 ↔ (2 : ℤ) ∣ ordPrime K v d := by
  change (Int.quotientZMultiplesNatEquivZMod 2).toMultiplicative
    (Multiplicative.ofAdd (QuotientAddGroup.mk
      (s := AddSubgroup.zmultiples (2 : ℤ))
      (Multiplicative.toAdd (v.valuationOfNeZero d)))) = 1 ↔ _
  rw [← map_one (Int.quotientZMultiplesNatEquivZMod 2).toMultiplicative,
    MulEquiv.apply_eq_iff_eq]
  change QuotientAddGroup.mk (s := AddSubgroup.zmultiples (2 : ℤ))
    (Multiplicative.toAdd (v.valuationOfNeZero d)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  simp [Int.mem_zmultiples_iff, ordPrime]

theorem squareClass_mem_smallTwistSubgroup_iff (Y : ℕ) (d : Kˣ) :
    squareClass d ∈ smallTwistSubgroup K Y ↔
      ∀ v : FinitePrime K, (6 : 𝓞 K) ∉ v.asIdeal → Y < v.asIdeal.absNorm →
        (2 : ℤ) ∣ ordPrime K v d := by
  change (∀ v : FinitePrime K, v ∉ smallPrimes K Y →
    v.valuationOfNeZeroMod 2 (squareClass d) = 1) ↔ _
  simp only [valuation_mod_two_eq_one_iff, smallPrimes, Set.mem_ofPred_eq, not_or,
    not_le, and_imp]

theorem exists_odd_large_prime (Y : ℕ) (d : Kˣ)
    (hd : squareClass d ∉ smallTwistSubgroup K Y) :
    ∃ v : FinitePrime K, (6 : 𝓞 K) ∉ v.asIdeal ∧ Y < v.asIdeal.absNorm ∧
      ¬ (2 : ℤ) ∣ ordPrime K v d := by
  obtain ⟨v,h6,hY,hv⟩ := exists_large_prime_of_not_mem K Y (squareClass d) hd
  exact ⟨v,h6,hY,fun h => hv ((valuation_mod_two_eq_one_iff K v d).mpr h)⟩

theorem smallTwistSubgroup_mono {Y Z : ℕ} (hYZ : Y ≤ Z) :
    smallTwistSubgroup K Y ≤ smallTwistSubgroup K Z :=
  IsDedekindDomain.selmerGroup.monotone (fun _ hv => hv.imp id (fun hn => hn.trans hYZ))

/-- A missing twist in the full orbit is represented by an element with an
odd valuation away from the small primes. This uses the actual twist action
and the same conductor sample as the matching proof. -/
theorem missing_twist_large_prime (F : Family K) (h : FiniteCutoffs F)
    (hfin : SquareSelmerFiniteness K) (Y : ℕ) (X : ℝ) (E : IsoClass K)
    (hreg : regularClass E = true)
    (hbad : outsideSubgroupEvent F h (smallTwistGroup K hfin Y) X E) :
    ∃ d : Kˣ, twist (squareClass d) E ∈ sample F h X ∧
      ∃ v : FinitePrime K, (6 : 𝓞 K) ∉ v.asIdeal ∧ Y < v.asIdeal.absNorm ∧
        ¬ (2 : ℤ) ∣ ordPrime K v d := by
  obtain ⟨E',hE',horb,hne⟩ := hbad.resolve_left (by simp [hreg])
  have htop : restrictedOrbit (⊤ : Subgroup (SquareClasses K)) E =
      restrictedOrbit (⊤ : Subgroup (SquareClasses K)) E' := by
    induction E using Quotient.inductionOn with
    | _ p =>
      induction E' using Quotient.inductionOn with
      | _ q =>
        obtain ⟨u,hu,hv⟩ : (scale K 1).r p q := Quotient.exact horb
        exact (restrictedOrbit_eq_iff ⊤ p q).mpr ⟨u, Subgroup.mem_top _, hu,hv⟩
  obtain ⟨d,hd⟩ := (restrictedOrbit_iff_twist ⊤ E E').mp htop
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (squares K) d.val
  change squareClass u = d.val at hu
  have hut : twist (squareClass u) E = E' := hu ▸ hd
  have hnot : squareClass u ∉ smallTwistSubgroup K Y := by
    intro hm
    apply hne
    exact (restrictedOrbit_iff_twist _ E E').mpr ⟨⟨squareClass u,hm⟩,hut⟩
  exact ⟨u,hut ▸ hE',exists_odd_large_prime K Y u hnot⟩

end SelmerRank
