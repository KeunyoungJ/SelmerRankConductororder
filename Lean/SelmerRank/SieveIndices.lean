import SelmerRank.SieveHaarSeries
import SelmerRank.IntegralContentSeries
import SelmerRank.RawPairMoment

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def signedPositiveOrder (a : LocalExponentList K) (v : FinitePrime K) : ℕ :=
  if h : v ∈ a.1 then a.2 ⟨v,h⟩ else 0

def signedNegativeOrder (a : LocalExponentList K) (v : FinitePrime K) : ℕ :=
  if h : v ∈ a.1 then if a.2 ⟨v,h⟩ = 0 then 1 else 0 else 0

theorem signedOrders_cofinite (a : LocalExponentList K) :
    (∀ᶠ v in cofinite, signedPositiveOrder a v = 0) ∧
      ∀ᶠ v in cofinite, signedNegativeOrder a v = 0 := by
  have h : ∀ᶠ v in cofinite, v ∉ a.1 := eventually_cofinite.mpr (by convert a.1.finite_toSet using 1; ext v; simp)
  exact ⟨h.mono fun v hv => by simp [signedPositiveOrder,hv],
    h.mono fun v hv => by simp [signedNegativeOrder,hv]⟩

theorem idealOfOrders_nonzero (f : FinitePrime K → ℕ)
    (hf : ∀ᶠ v in cofinite, f v = 0) : idealOfOrders f ≠ 0 := by
  have h := orderProduct_pos (fun v => (f v:ℤ)) (hf.mono fun v h => by simp [h])
  rw [← idealOfOrders_norm f hf] at h
  intro hz
  simp [hz] at h

def integralIdealOfOrders (f : FinitePrime K → ℕ)
    (hf : ∀ᶠ v in cofinite, f v = 0) : IntegralContent K :=
  ⟨idealOfOrders f,mem_nonZeroDivisors_iff_ne_zero.mpr (idealOfOrders_nonzero f hf)⟩

theorem idealOfOrders_count (f : FinitePrime K → ℕ) (hf : ∀ᶠ v in cofinite, f v = 0)
    (v : FinitePrime K) :
    FractionalIdeal.count K v (idealOfOrders f : NFFractionalIdeal K) = f v := by
  unfold idealOfOrders
  rw [FractionalIdeal.coeIdeal_finprod (S := (𝓞 K)⁰) (P := K) (f := fun v : FinitePrime K => v.asIdeal ^ f v) le_rfl]
  simp_rw [FractionalIdeal.coeIdeal_pow,← zpow_natCast]
  exact FractionalIdeal.count_finprod K v _ (hf.mono fun v h => by simp [h])

def signedPositiveIdeal (a : LocalExponentList K) : IntegralContent K :=
  integralIdealOfOrders (signedPositiveOrder a) (signedOrders_cofinite a).1

def signedNegativeIdeal (a : LocalExponentList K) : IntegralContent K :=
  integralIdealOfOrders (signedNegativeOrder a) (signedOrders_cofinite a).2

theorem signedSieveOrder_sum (a : LocalExponentList K) (v : FinitePrime K) :
    signedPositiveOrder a v + signedNegativeOrder a v =
      if h : v ∈ a.1 then signedLocalExponent (a.2 ⟨v,h⟩) else 0 := by
  by_cases h : v ∈ a.1
  · simp only [signedPositiveOrder,signedNegativeOrder,dite_eq_left h]
    by_cases he : a.2 ⟨v,h⟩ = 0
    · simp [he,signedLocalExponent]
    · simp [he,signedLocalExponent]
      omega
  · simp [signedPositiveOrder,signedNegativeOrder,h]

theorem signedSieveNorm_ideal (a : LocalExponentList K) :
    signedSieveNorm a = (excessNorm (signedPositiveIdeal a))*(excessNorm (signedNegativeIdeal a)) := by
  unfold signedPositiveIdeal signedNegativeIdeal excessNorm integralIdealOfOrders
  rw [idealOfOrders_norm _ (signedOrders_cofinite a).1,idealOfOrders_norm _ (signedOrders_cofinite a).2,
    ← orderProduct_add _ _ ((signedOrders_cofinite a).1.mono fun v h => by simp [h])
      ((signedOrders_cofinite a).2.mono fun v h => by simp [h])]
  rw [orderProduct_eq_prod _ a.1 (by intro v hv; simp [signedPositiveOrder,signedNegativeOrder,hv])]
  rw [← Finset.prod_attach]
  unfold signedSieveNorm
  apply Finset.prod_congr rfl
  intro v _
  rw [show (signedPositiveOrder a v.val:ℤ)+(signedNegativeOrder a v.val:ℤ) =
      (signedLocalExponent (a.2 v):ℤ) from by
    exact_mod_cast (show signedPositiveOrder a v.val + signedNegativeOrder a v.val =
      signedLocalExponent (a.2 v) from by rw [signedSieveOrder_sum,dite_eq_left v.property])]
  rw [zpow_natCast]

theorem signedIdealPair_injective :
    Function.Injective (fun a : LocalExponentList K => (signedPositiveIdeal a,signedNegativeIdeal a)) := by
  intro a b h
  have hpos (v : FinitePrime K) : signedPositiveOrder a v = signedPositiveOrder b v := by
    have h' := congrArg (fun c : IntegralContent K => contentAt c v) (congrArg Prod.fst h)
    change FractionalIdeal.count K v (idealOfOrders (signedPositiveOrder a):NFFractionalIdeal K) =
      FractionalIdeal.count K v (idealOfOrders (signedPositiveOrder b):NFFractionalIdeal K) at h'
    rw [idealOfOrders_count _ (signedOrders_cofinite a).1,idealOfOrders_count _ (signedOrders_cofinite b).1] at h'
    exact_mod_cast h'
  have hneg (v : FinitePrime K) : signedNegativeOrder a v = signedNegativeOrder b v := by
    have h' := congrArg (fun c : IntegralContent K => contentAt c v) (congrArg Prod.snd h)
    change FractionalIdeal.count K v (idealOfOrders (signedNegativeOrder a):NFFractionalIdeal K) =
      FractionalIdeal.count K v (idealOfOrders (signedNegativeOrder b):NFFractionalIdeal K) at h'
    rw [idealOfOrders_count _ (signedOrders_cofinite a).2,idealOfOrders_count _ (signedOrders_cofinite b).2] at h'
    exact_mod_cast h'
  have hmem (v : FinitePrime K) :
      (v ∈ a.1) ↔ 0 < signedPositiveOrder a v + signedNegativeOrder a v := by
    rw [signedSieveOrder_sum]
    by_cases hv : v ∈ a.1 <;> simp [hv,signedLocalExponent]
  have hmem' (v : FinitePrime K) :
      (v ∈ b.1) ↔ 0 < signedPositiveOrder b v + signedNegativeOrder b v := by
    rw [signedSieveOrder_sum]
    by_cases hv : v ∈ b.1 <;> simp [hv,signedLocalExponent]
  have hS : a.1 = b.1 := by
    ext v
    rw [hmem,hmem',hpos,hneg]
  rcases a with ⟨S,f⟩
  rcases b with ⟨T,g⟩
  dsimp at hS
  subst T
  congr 1
  funext v
  have hh := hpos v.val
  simpa [signedPositiveOrder,v.property] using hh

theorem signedSieveNorm_finite (Y : ℝ) :
    {a : LocalExponentList K | signedSieveNorm a ≤ Y}.Finite := by
  let S := {c : IntegralContent K | excessNorm c ≤ Y}
  have hf : S.Finite := by
    apply Set.Finite.of_finite_image (f := fun c : IntegralContent K => c.val) _ Subtype.val_injective.injOn
    apply (Ideal.finite_setOfPred_absNorm_le ⌈Y⌉₊).subset
    rintro I ⟨c,hc,rfl⟩
    change (c.val.absNorm:ℝ) ≤ Y at hc
    exact_mod_cast hc.trans (Nat.le_ceil Y)
  apply ((hf.prod hf).preimage signedIdealPair_injective.injOn).subset
  intro a ha
  rw [Set.mem_ofPred_eq,signedSieveNorm_ideal] at ha
  exact ⟨(le_mul_of_one_le_right (zero_le_one.trans (excessNorm_one_le _)) (excessNorm_one_le _)).trans ha,
    (le_mul_of_one_le_left (zero_le_one.trans (excessNorm_one_le _)) (excessNorm_one_le _)).trans ha⟩

def signedSieveCutoff (K : Type) [Field K] [NumberField K] (Y : ℝ) : Finset (LocalExponentList K) :=
  (signedSieveNorm_finite (K := K) Y).toFinset

end SelmerRank
