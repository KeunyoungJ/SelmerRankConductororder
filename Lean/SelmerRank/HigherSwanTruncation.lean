import SelmerRank.HigherSwanTame

/-! Eventual vanishing of the ramification terms in every residue characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : Type) [Field L] [Algebra (LocalField v) L] [FiniteDimensional (LocalField v) L]
local notation "F" => LocalField v
local notation "B" => localExtensionIntegers v L

theorem local_lower_separation (σ : L ≃ₐ[LocalField v] L) (h : ∀ i, σ ∈ localLowerGroup v L i) :
    σ = 1 := by
  let : IsNoetherianRing B := local_integral_noetherian v L
  let J := Ideal.jacobson (⊥ : Ideal B)
  have hJ : J ≠ ⊤ := fun he => bot_ne_top (Ideal.jacobson_eq_top_iff.mp he)
  have hz (x : B) : σ x.val = x.val := by
    let z := localIntegralMap v L σ x - x
    have hz : z ∈ (⊥ : Ideal B) := by
      rw [← Ideal.iInf_pow_eq_bot_of_isDomain J hJ]
      apply (Submodule.mem_iInf _).mpr
      intro i
      obtain ⟨y,hy,he⟩ := h i x
      have h' : z = y := Subtype.ext he.symm
      rw [h']
      exact Ideal.pow_le_pow_right (Nat.le_succ _) hy
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  apply AlgEquiv.ext
  intro x
  obtain ⟨a,b,_,rfl⟩ := local_integral_fraction v L x
  rw [map_div₀,hz,hz]
  rfl

theorem local_lower_eventual : ∀ᶠ i in atTop, ∀ σ ∈ localLowerGroup v L i, σ = 1 := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ht : ∀ᶠ i in atTop, ∀ σ : L ≃ₐ[F] L, σ ∈ localLowerGroup v L i → σ = 1 := by
    apply eventually_all.mpr
    intro σ
    by_cases hσ : σ = 1
    · exact Eventually.of_forall (fun _ _ => hσ)
    obtain ⟨i,hi⟩ := not_forall.mp (mt (local_lower_separation v L σ) hσ)
    filter_upwards [eventually_ge_atTop i] with j hj he
    apply False.elim
    apply hi
    intro x
    obtain ⟨y,hy,h⟩ := he x
    exact ⟨y,Ideal.pow_le_pow_right (Nat.succ_le_succ hj) hy,h⟩
  exact ht


variable (W : WeierstrassCurve (LocalField v))
local notation "D" => localDivisionField v W

theorem local_swan_eventually_zero (hW : W.Δ ≠ 0) :
    ∀ᶠ i in atTop, localSwanTerm v W (i+1) = 0 := by
  let : FiniteDimensional F D := local_division_field_finite v W hW
  obtain ⟨N,hN⟩ := eventually_atTop.1 (local_lower_eventual v D)
  filter_upwards [eventually_ge_atTop N] with i hi
  exact local_swan_zero_at v W hW _ (hN _ (hi.trans (Nat.le_succ i)))

theorem local_swan_sum_stable (hW : W.Δ ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∑ i ∈ Finset.range n, localSwanTerm v W (i+1) =
      ∑ i ∈ Finset.range N, localSwanTerm v W (i+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (local_swan_eventually_zero v W hW)
  refine ⟨N,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Finset.sum_range_succ,hN _ hn,add_zero,ih]

theorem local_swan_iff_sum (hW : W.Δ ≠ 0) (s : ℕ) :
    IsLocalSwan v W s ↔
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range n, localSwanTerm v W (j+1) =
      Nat.card (localLowerGroup v D 0) * s := by
  let : FiniteDimensional F D := local_division_field_finite v W hW
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Nonempty (localLowerGroup v D 0) := (local_lower_group_nonempty v W 0).to_subtype
  exact ⟨fun h => h.2.2.2,fun h => ⟨inferInstance,Nat.card_pos,local_fixed_torsion_size v W hW,h⟩⟩

theorem local_swan_exists_iff (hW : W.Δ ≠ 0) :
    (∃ s, IsLocalSwan v W s) ↔
    ∀ᶠ n : ℕ in atTop, Nat.card (localLowerGroup v D 0) ∣
      ∑ j ∈ Finset.range n, localSwanTerm v W (j+1) := by
  constructor
  · rintro ⟨s,hs⟩
    exact ((local_swan_iff_sum v W hW s).mp hs).mono fun n hn => ⟨s,hn⟩
  intro h
  obtain ⟨N,hN⟩ := local_swan_sum_stable v W hW
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop N).and h).exists
  obtain ⟨s,he⟩ := hs
  refine ⟨s,(local_swan_iff_sum v W hW s).mpr ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hN m hm).trans ((hN n hn).symm.trans he)

end SelmerRank.HigherRecord

