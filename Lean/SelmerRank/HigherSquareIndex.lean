import SelmerRank.HigherQuadraticGlobalUnits
import SelmerRank.PowerSelmerFinite
import SelmerRank.CubicDivisor

/-! Square indices in a field and in the subgroup of S-units. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain Subgroup
open scoped NumberField Classical nonZeroDivisors
namespace SelmerRank.HigherRecord
open CubicNormIndex CubicDivisor

variable {F : Type} [Field F] [CharZero F]

theorem square_index_torsion (H J : Subgroup Fˣ) (h : H ≤ J) (hi : H.relIndex J ≠ 0)
    (hk : (powMonoidHom 2 : Fˣ →* Fˣ).ker ⊓ H = ⊥)
    (hJ : (powMonoidHom 2 : Fˣ →* Fˣ).ker ≤ J) :
    (J.map (powMonoidHom 2)).relIndex J = 2 * (H.map (powMonoidHom 2)).relIndex H := by
  have ht : Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).ker = 2 :=
    (IsPrimitiveRoot.neg_one (R:=F) 0 (by decide)).card_rootsOfUnity
  have he := index_factor (powMonoidHom 2) H J h
  rw [inf_of_le_left hJ,←inf_relIndex_right,inf_comm H,hk,relIndex_bot_left,ht] at he
  have hp (G : Subgroup Fˣ) : G.map (powMonoidHom 2) ≤ G :=
    map_le_iff_le_comap.mpr (fun _ hx => G.pow_mem hx _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
  rw [mul_comm _ (H.relIndex J),←he,mul_assoc,
    relIndex_mul_relIndex _ _ _ (map_mono h) (hp J),he,mul_assoc,
    relIndex_mul_relIndex _ _ _ (hp H) h]

variable {K : Type} [Field K] [NumberField K]

def SUnits (S : Finset (FinitePrime K)) : Subgroup Kˣ where
  carrier := {x | ∀ v, v ∉ S → ordPrime K v x = 0}
  one_mem' v _ := by simp [ordPrime]
  mul_mem' hx hy v hv := by rw [ordPrime_mul,hx v hv,hy v hv,add_zero]
  inv_mem' {x} hx v hv := by
    have e := ordPrime_mul v x⁻¹ x
    rw [inv_mul_cancel] at e
    rw [hx v hv,add_zero] at e
    exact e.symm.trans (by simp [ordPrime])

theorem SUnits_empty : SUnits (∅ : Finset (FinitePrime K)) = (integralUnits K).range := by
  rw [integralUnits_range]
  ext x
  change (∀ v, v ∉ (∅ : Finset (FinitePrime K)) → ordPrime K v x = 0) ↔ singleton K x = 1
  constructor
  · intro h
    apply Units.ext
    apply fractionalIdeal_eq_of_counts (singleton K x).ne_zero one_ne_zero
    intro v
    change FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K)) = _
    rw [FractionalIdeal.count_one,← ordPrime_eq_count]
    exact h v (Finset.notMem_empty v)
  · intro h v _
    rw [ordPrime_eq_count,show FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K) = 1 from
      congrArg Units.val h,FractionalIdeal.count_one]

theorem SUnits_square_empty :
    ((SUnits (∅ : Finset (FinitePrime K))).map (powMonoidHom 2)).relIndex (SUnits ∅) =
      2 ^ Fintype.card (InfinitePlace K) := by
  let m := Units.torsionOrder K
  have hm : 0 < m := Units.torsionOrder_pos K
  have h : (unitPower K m).range ≤ (integralUnits K).range := by
    rintro _ ⟨x,rfl⟩
    exact (integralUnits K).range.pow_mem ⟨x,rfl⟩ m
  have ht : (powMonoidHom 2 : Kˣ →* Kˣ).ker ≤ (integralUnits K).range := by
    rw [← SUnits_empty]
    intro x hx v _
    have he := ordPrime_pow v x 2
    rw [show x ^ 2 = 1 from hx,show ordPrime K v 1 = 0 by simp [ordPrime]] at he
    omega
  rw [SUnits_empty,square_index_torsion _ _ h (unitPower_finite K m hm)
    (unitPower_noSquare K m hm dvd_rfl) ht,unitPower_square K m hm dvd_rfl,← pow_succ']
  unfold Units.rank
  congr 1
  have hp : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  omega


theorem square_index_step {A : Type} [CommGroup A] (f : A →* Multiplicative ℤ)
    (J : Subgroup A) (hex : ∃ x ∈ J, f x ≠ 1) :
    (J.map (powMonoidHom 2)).relIndex J = 2 *
      ((f.ker ⊓ J).map (powMonoidHom 2)).relIndex (f.ker ⊓ J) := by
  have h : J.map (powMonoidHom 2) ≤ J :=
    map_le_iff_le_comap.mpr (fun _ hx => J.pow_mem hx _)
  have e := index_factor f _ _ h
  have he : J.map (powMonoidHom 2) ⊓ (f.ker ⊓ J) = (f.ker ⊓ J).map (powMonoidHom 2) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,h₀,_⟩
      refine ⟨y,⟨?_,hy⟩,rfl⟩
      exact (pow_eq_one_iff_left (by decide : 2 ≠ 0)).mp ((map_pow f y 2).symm.trans h₀)
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy.2,rfl⟩,(f.ker ⊓ J).pow_mem hy 2⟩
  have hc : f.comp (powMonoidHom 2) = (powMonoidHom 2).comp f :=
    MonoidHom.ext fun x => map_pow f x 2
  rw [← inf_relIndex_right,he,map_map,hc,← map_map] at e
  obtain ⟨g,hg⟩ := (J.map f).isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  have hn : g ≠ 1 := by
    intro he'
    obtain ⟨x,hx,hx'⟩ := hex
    have hi : f x ∈ zpowers g := hg.symm ▸ (show f x ∈ J.map f from ⟨x,hx,rfl⟩)
    obtain ⟨n,hn⟩ := mem_zpowers_iff.mp hi
    exact hx' (hn.symm.trans (by rw [he',one_zpow]))
  have ho : orderOf g = 0 :=
    orderOf_eq_zero_iff'.mpr fun n hn' h' => hn ((pow_eq_one_iff_left hn'.ne').mp h')
  rw [←hg,MonoidHom.map_zpowers,powMonoidHom_apply,show g^2 = g^(2:ℤ) by norm_num,
    relIndex_zpowers_zpow,ho,show (2:ℤ).gcd (0:ℕ) = 2 by decide,mul_comm] at e
  exact e.symm

theorem SUnits_prime (S : Finset (FinitePrime K)) (v : FinitePrime K) :
    ∃ x ∈ SUnits (insert v S), v.valuationOfNeZero x ≠ 1 := by
  let I := Units.mk0 (v.asIdeal : NFFractionalIdeal K) (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  let n := Fintype.card (ClassGroup (𝓞 K))
  have h : I^n ∈ (singleton K).range := by
    rw [singleton_range,MonoidHom.mem_ker,map_pow]
    exact pow_card_eq_one
  obtain ⟨x,hx⟩ := h
  have he (w : FinitePrime K) : ordPrime K w x =
      n * FractionalIdeal.count K w (v.asIdeal : NFFractionalIdeal K) := by
    rw [ordPrime_eq_count,show FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K) =
      (v.asIdeal : NFFractionalIdeal K)^n from (congrArg Units.val hx).trans (Units.val_pow_eq_pow_val _ _),
      FractionalIdeal.count_pow]
  refine ⟨x,fun w hw => ?_,fun h' => ?_⟩
  · rw [he,FractionalIdeal.count_maximal_coprime _ _ (Ne.symm (show w ≠ v from fun he => hw (he ▸ Finset.mem_insert_self _ _))),mul_zero]
  · have ho : ordPrime K v x = 0 := by rw [ordPrime,h']; rfl
    rw [he,FractionalIdeal.count_self,mul_one] at ho
    exact (Fintype.card_pos (α:=ClassGroup (𝓞 K))).ne' (by exact_mod_cast ho)


theorem SUnits_insert (S : Finset (FinitePrime K)) (v : FinitePrime K) (hv : v ∉ S) :
    (v.valuationOfNeZero (K:=K)).ker ⊓ SUnits (insert v S) = SUnits S := by
  ext x
  have he : x ∈ (v.valuationOfNeZero (K:=K)).ker ↔ ordPrime K v x = 0 := by
    rw [MonoidHom.mem_ker]
    rw [ordPrime,neg_eq_zero]
    exact Multiplicative.toAdd.injective.eq_iff.symm
  constructor
  · rintro ⟨h,h'⟩ w hw
    by_cases hwv : w = v
    · rw [hwv]
      exact he.mp h
    exact h' w (by simp [hw,hwv])
  · intro h
    exact ⟨he.mpr (h v hv),fun w hw => h w (fun hw' => hw (Finset.mem_insert_of_mem hw'))⟩

theorem SUnits_square_index (S : Finset (FinitePrime K)) :
    ((SUnits S).map (powMonoidHom 2)).relIndex (SUnits S) =
      2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using (SUnits_square_empty (K:=K))
  | @insert v S hv ih =>
    rw [square_index_step v.valuationOfNeZero _ (SUnits_prime S v),SUnits_insert S v hv,ih,
      Finset.card_insert_of_notMem hv,← add_assoc,pow_succ']

theorem SUnits_square_image (S : Finset (FinitePrime K)) :
    Nat.card ((SUnits S).map (powerClass 2)) = 2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
  rw [←relIndex_ker,←inf_relIndex_right]
  have h : (powerClass (K:=K) 2).ker ⊓ SUnits S = (SUnits S).map (powMonoidHom 2) := by
    rw [show (powerClass (K:=K) 2).ker = (powMonoidHom 2).range from QuotientGroup.ker_mk' _]
    ext x
    constructor
    · rintro ⟨⟨y,rfl⟩,hy⟩
      refine ⟨y,fun v hv => ?_,rfl⟩
      have he := hy v hv
      rw [powMonoidHom_apply,ordPrime_pow] at he
      omega
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩,(SUnits S).pow_mem hx 2⟩
  rw [h,SUnits_square_index S]

abbrev SquareSelmer (S : Finset (FinitePrime K)) :=
  selmerGroup (K := K) (S := (S : Set (FinitePrime K))) (n := 2)

theorem square_selmer_lower (S : Finset (FinitePrime K)) :
    2 ^ (Fintype.card (InfinitePlace K) + S.card) ≤ Nat.card (SquareSelmer S) := by
  have h : (SUnits S).map (powerClass 2) ≤ SquareSelmer S := by
    rintro _ ⟨x,hx,rfl⟩ v hv
    exact (valuation_mod_eq_one_iff 2 v x).mpr (by rw [hx v hv]; exact dvd_zero _)
  let : Finite (SquareSelmer S) :=
    powerSelmerFiniteness_proved (K:=K) S 2 S.finite_toSet (by decide)
  rw [← SUnits_square_image S]
  exact Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

end SelmerRank.HigherRecord
