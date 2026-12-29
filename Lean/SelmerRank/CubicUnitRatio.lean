import SelmerRank.CubicNormIndex
import SelmerRank.MordellWeil
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! Unit indices for the cyclic cubic norm. The finite-index comparison
allows torsion in the original group of units. -/
set_option autoImplicit false
noncomputable section
open Subgroup

namespace SelmerRank.CubicNormIndex
variable {A : Type} [CommGroup A]

theorem unit_index_compare (P U : Subgroup A) (h : P ≤ U) (N d : A →* A)
    (hN : U.map N ≤ U ⊓ d.ker) (hd : P.map N ≤ P ⊓ d.ker) :
    unitIndex P N d * P.relIndex (U ⊓ d.ker) * P.relIndex (U ⊓ N.ker) =
      unitIndex U N d * P.relIndex U := by
  have h₁ := index_factor N P U h
  rw [inf_comm N.ker] at h₁
  have h₂ := relIndex_mul_relIndex (P.map N) (P ⊓ d.ker) (U ⊓ d.ker) hd
    (inf_le_inf_right _ h)
  have e := inf_relIndex_right P (U ⊓ d.ker)
  rw [← inf_assoc, inf_eq_left.mpr h] at e
  rw [e] at h₂
  have h₃ := relIndex_mul_relIndex (P.map N) (U.map N) (U ⊓ d.ker) (map_mono h) hN
  unfold unitIndex
  rw [h₂, ← h₃, ← h₁]
  ac_rfl

theorem unit_ratio_transfer (P U : Subgroup A) (h : P ≤ U) (hi : P.relIndex U ≠ 0)
    (N d : A →* A) (hN : U.map N ≤ U ⊓ d.ker) (hd : U.map d ≤ U ⊓ N.ker)
    (hN' : P.map N ≤ P ⊓ d.ker) (hd' : P.map d ≤ P ⊓ N.ker)
    (hv : unitIndex P N d ≠ 0) (hr : unitIndex P d N = 3 * unitIndex P N d) :
    unitIndex U N d ≠ 0 ∧ unitIndex U d N = 3 * unitIndex U N d := by
  have a := unit_index_compare P U h N d hN hN'
  have b := unit_index_compare P U h d N hd hd'
  have hx := index_factor N P U h
  have hy := index_factor d P U h
  rw [inf_comm N.ker] at hx
  rw [inf_comm d.ker] at hy
  have hp := a.symm.trans_ne (mul_ne_zero (mul_ne_zero hv (left_ne_zero_of_mul (hy.trans_ne hi)))
    (left_ne_zero_of_mul (hx.trans_ne hi)))
  refine ⟨left_ne_zero_of_mul hp, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
  rw [← b, mul_assoc 3, ← a, hr]
  ac_rfl

theorem cube_index (H : Subgroup A) [Module.Finite ℤ ↥H.toAddSubgroup.toIntSubmodule]
    [Module.Free ℤ ↥H.toAddSubgroup.toIntSubmodule] :
    (H.map (powMonoidHom 3)).relIndex H = 3 ^ Module.finrank ℤ (Additive H) :=
  AddSubgroup.relIndex_map_nsmul 3 H.toAddSubgroup

theorem unit_index_factor (P : Subgroup A) (N d : A →* A)
    (hN : P.map N ≤ P ⊓ d.ker) :
    ((P ⊓ d.ker).map N).relIndex (P ⊓ d.ker) =
      unitIndex P N d * ((P ⊓ d.ker) ⊔ (P ⊓ N.ker)).relIndex P := by
  let S := (P ⊓ d.ker) ⊔ (P ⊓ N.ker)
  have hs : S ≤ P := sup_le inf_le_left inf_le_left
  have he := index_factor N S P hs
  rw [inf_comm N.ker, relIndex_eq_one.mpr le_sup_right, one_mul, Subgroup.map_sup,
    eq_bot_iff.mpr (show (P ⊓ N.ker).map N ≤ ⊥ from map_le_iff_le_comap.mpr inf_le_right),
    sup_bot_eq] at he
  change _ = _ * S.relIndex P
  rw [← he, unitIndex, mul_comm, relIndex_mul_relIndex _ _ _ (map_mono inf_le_left) hN]

theorem cube_index_finite (H J : Subgroup A) (h : H ≤ J) (hj : H.relIndex J ≠ 0)
    (hk : (powMonoidHom 3 : A →* A).ker ⊓ J = ⊥) :
    (H.map (powMonoidHom 3)).relIndex H = (J.map (powMonoidHom 3)).relIndex J := by
  have he := index_factor (powMonoidHom 3) H J h
  rw [hk, relIndex_bot_right, one_mul] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj)
  have hp (G : Subgroup A) : G.map (powMonoidHom 3) ≤ G :=
    map_le_iff_le_comap.mpr (fun _ hx => G.pow_mem hx _)
  rw [relIndex_mul_relIndex _ _ _ (hp H) h, ← he, mul_comm ((J.map (powMonoidHom 3)).relIndex J),
    relIndex_mul_relIndex _ _ _ (map_mono h) (hp J)]

theorem cube_index_kernel (P : Subgroup A) (N : A →* A)
    (hN : P.map N ≤ P) (hk : (powMonoidHom 3 : A →* A).ker ⊓ P = ⊥) :
    (P.map (powMonoidHom 3)).relIndex P =
      ((P ⊓ N.ker).map (powMonoidHom 3)).relIndex (P ⊓ N.ker) *
      ((P.map N).map (powMonoidHom 3)).relIndex (P.map N) := by
  have h := index_factor N (P.map (powMonoidHom 3)) P
    (map_le_iff_le_comap.mpr (fun _ hx => P.pow_mem hx _))
  have e : (powMonoidHom 3).comp N = N.comp (powMonoidHom 3) := by
    ext x
    exact (map_pow N x 3).symm
  have h' : P.map (powMonoidHom 3) ⊓ (P ⊓ N.ker) = (P ⊓ N.ker).map (powMonoidHom 3) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,_,hn⟩
      refine ⟨y,⟨hy,?_⟩,rfl⟩
      apply (eq_bot_iff.mp hk : _ ≤ ⊥)
      refine ⟨?_,hN ⟨y,hy,rfl⟩⟩
      change N y ^ 3 = 1
      rw [← map_pow]
      exact hn
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,P.pow_mem hy _,N.ker.pow_mem hn _⟩
  rw [inf_comm N.ker, ← inf_relIndex_right _ (P ⊓ N.ker), h', map_map, ← e, ← map_map] at h
  exact h.symm

theorem difference_square (P : Subgroup A) (s : A →* A) (h : P.map s ≤ P)
    (hs : ∀ x, s (s (s x)) = x) :
    ((P ⊓ (cyclicNorm s).ker).map (cyclicDiff s)).map (cyclicDiff s) =
      (P ⊓ (cyclicNorm s).ker).map (powMonoidHom 3) := by
  let Y := P ⊓ (cyclicNorm s).ker
  have hy (x : A) (hx : x ∈ Y) : s x ∈ Y := by
    refine ⟨h ⟨x,hx.1,rfl⟩,?_⟩
    change s x * s (s x) * s (s (s x)) = 1
    rw [hs, mul_comm, ← mul_assoc]
    exact hx.2
  have hd (x : A) (hx : x ∈ Y) : cyclicDiff s (cyclicDiff s x) = (s x)⁻¹ ^ 3 := by
    have he : x * s x * s (s x) = 1 := hx.2
    change s (s x / x) / (s x / x) = _
    rw [map_div, inv_pow]
    calc
      _ = (x * s x * s (s x)) * (s x ^ 3)⁻¹ := by
        simp only [div_eq_mul_inv, pow_succ, mul_inv_rev, inv_inv, pow_zero, inv_one, mul_one]
        calc
          _ = (x * s (s x)) * (s x)⁻¹ * (s x)⁻¹ := by ac_rfl
          _ = (x * s (s x)) * (s x * (s x)⁻¹) * (s x)⁻¹ * (s x)⁻¹ := by rw [mul_inv_cancel,mul_one]
          _ = _ := by ac_rfl
      _ = _ := by rw [he, one_mul]
  rw [map_map]
  ext x
  constructor
  · rintro ⟨y,hy',rfl⟩
    exact ⟨(s y)⁻¹,Y.inv_mem (hy y hy'), (hd y hy').symm⟩
  · rintro ⟨y,hy',rfl⟩
    refine ⟨(s (s y))⁻¹,Y.inv_mem (hy _ (hy _ hy')),?_⟩
    rw [MonoidHom.comp_apply, hd _ (Y.inv_mem (hy _ (hy _ hy'))), map_inv, hs, inv_inv]
    rfl

theorem unit_ratio_free (P : Subgroup A) (s : A →* A) (h : P.map s ≤ P)
    (hs : ∀ x, s (s (s x)) = x) (hk : (powMonoidHom 3 : A →* A).ker ⊓ P = ⊥)
    (r : ℕ) (hP : (P.map (powMonoidHom 3)).relIndex P = 3 ^ (3*r+2))
    (hX : ((P ⊓ (cyclicDiff s).ker).map (powMonoidHom 3)).relIndex
      (P ⊓ (cyclicDiff s).ker) = 3 ^ r) :
    unitIndex P (cyclicNorm s) (cyclicDiff s) ≠ 0 ∧
    unitIndex P (cyclicDiff s) (cyclicNorm s) = 3 * unitIndex P (cyclicNorm s) (cyclicDiff s) := by
  let N := cyclicNorm s
  let d := cyclicDiff s
  let X := P ⊓ d.ker
  let Y := P ⊓ N.ker
  let q := (X ⊔ Y).relIndex P
  have hn : P.map N ≤ X := by
    refine le_inf ?_ ((map_le_range _ _).trans (norm_fixed s hs))
    rintro _ ⟨x,hx,rfl⟩
    exact P.mul_mem (P.mul_mem hx (h ⟨x,hx,rfl⟩)) (h ⟨_,h ⟨x,hx,rfl⟩,rfl⟩)
  have hd : P.map d ≤ Y := by
    refine le_inf ?_ ((map_le_range _ _).trans (difference_killed s hs))
    rintro _ ⟨x,hx,rfl⟩
    exact P.div_mem (h ⟨x,hx,rfl⟩) hx
  have hx : X.map N = X.map (powMonoidHom 3) := by
    have ef (x : A) (hx : x ∈ X) : N x = powMonoidHom 3 x := by
      have e : s x = x := div_eq_one.mp hx.2
      change x * s x * s (s x) = x ^ 3
      rw [e,e,pow_succ,pow_two]
    ext z
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,(ef x hx).symm.trans he⟩,
      fun ⟨x,hx,he⟩ => ⟨x,hx,(ef x hx).trans he⟩⟩
  have a := unit_index_factor P N d hn
  rw [show P ⊓ d.ker = X from rfl,hx,hX] at a
  have b := unit_index_factor P d N hd
  rw [sup_comm] at b
  have c := cube_index_kernel P N (hn.trans inf_le_left) hk
  have hi : (P.map N).relIndex X ≠ 0 := left_ne_zero_of_mul (a.symm.trans_ne (pow_ne_zero _ (by decide)))
  have hj : (powMonoidHom 3 : A →* A).ker ⊓ X = ⊥ :=
    eq_bot_iff.mpr (inf_le_inf_left _ (show X ≤ P from inf_le_left) |>.trans (le_of_eq hk))
  rw [cube_index_finite _ _ hn hi hj,hX,hP] at c
  have hdY : Y.map d ≤ Y := (map_mono inf_le_left).trans hd
  have hdy : d.ker ⊓ Y = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,hy⟩
    have e : s x = x := div_eq_one.mp hx
    apply (eq_bot_iff.mp hk : _ ≤ ⊥)
    refine ⟨?_,hy.1⟩
    change x ^ 3 = 1
    have he : x * s x * s (s x) = 1 := hy.2
    rw [e,e] at he
    rw [pow_succ,pow_two,he]
  have e := index_factor d (Y.map d) Y hdY
  rw [hdy,relIndex_bot_right,one_mul] at e
  have ee := relIndex_mul_relIndex _ _ _ (map_mono hdY) hdY
  rw [e, difference_square P s h hs] at ee
  rw [show P ⊓ N.ker = Y from rfl, ← ee,
    show Y = P ⊓ N.ker from rfl,b] at c
  have he : (unitIndex P d N * q)^2 = (3 * (unitIndex P N d * q))^2 := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ r)
    change _ = (3 * (unitIndex P N d * (X ⊔ P ⊓ N.ker).relIndex P))^2 * _
    rw [← a, sq (unitIndex P d N * q)]
    rw [show q = (P ⊓ d.ker ⊔ P ⊓ N.ker).relIndex P from rfl, ← c, ← pow_succ', ← pow_mul, ← pow_add]
    congr 1
    omega
  exact ⟨hi, Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero
    (right_ne_zero_of_mul (a.symm.trans_ne (pow_ne_zero _ (by decide)))))
    (by rw [mul_assoc]; exact Nat.pow_left_inj (by decide : 2 ≠ 0) |>.mp he)⟩

section Field
open NumberField
open scoped NumberField nonZeroDivisors
variable (K : Type) [Field K] [NumberField K]

def integralUnits : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

omit [NumberField K] in
theorem integralUnits_injective : Function.Injective (integralUnits K) :=
  fun _ _ h => Units.ext (RingOfIntegers.coe_injective (congrArg Units.val h))

theorem integralUnits_range :
    (integralUnits K).range =
      (Units.map (FractionalIdeal.spanSingleton (𝓞 K)⁰ (P:=K)).toMonoidHom).ker := by
  ext x
  change _ ↔ Units.map (FractionalIdeal.spanSingleton (𝓞 K)⁰ (P:=K)).toMonoidHom x = 1
  rw [Units.ext_iff]
  change _ ↔ FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K) = 1
  rw [← show FractionalIdeal.spanSingleton (𝓞 K)⁰ (1:K) = 1 from map_one _, eq_comm,
    FractionalIdeal.spanSingleton_eq_spanSingleton]
  simp only [MonoidHom.mem_range, Units.ext_iff, integralUnits, Units.smul_def,
    Algebra.smul_def, mul_one]
  exact exists_congr fun _ => Iff.rfl

def unitPower (m : ℕ) : (𝓞 K)ˣ →* Kˣ :=
  (powMonoidHom m).comp (integralUnits K)

omit [NumberField K] in
theorem unitPower_ker (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m) :
    (unitPower K m).ker = Units.torsion K := by
  ext x
  change (integralUnits K x)^m = 1 ↔ _
  rw [← map_pow, ← map_one (integralUnits K), (integralUnits_injective K).eq_iff]
  constructor
  · exact fun hx => (CommGroup.mem_torsion x).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hx⟩)
  · intro hx
    obtain ⟨k,rfl⟩ := ht
    rw [pow_mul,Units.pow_torsionOrder_eq_one K hx,one_pow]

theorem cube_index_equiv {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) :
    (nsmulAddMonoidHom (α:=H) 3).range.index = (nsmulAddMonoidHom (α:=G) 3).range.index := by
  rw [← AddSubgroup.index_map_equiv _ e, AddEquiv.map_range_nsmulAddMonoidHom]

theorem unitPower_cube (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m) :
    ((unitPower K m).range.map (powMonoidHom 3)).relIndex (unitPower K m).range =
      3 ^ Units.rank K := by
  let e := QuotientGroup.quotientKerEquivRange (unitPower K m)
  have h := unitPower_ker K m hm ht
  let f : ((𝓞 K)ˣ ⧸ Units.torsion K) ≃* (unitPower K m).range := h ▸ e
  let H := (unitPower K m).range
  let g : Additive ((𝓞 K)ˣ ⧸ Units.torsion K) ≃+ H.toAddSubgroup := f.toAdditive
  have he := @cube_index_equiv (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) H.toAddSubgroup _ _ g
  rw [AddSubgroup.index_range_nsmul (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)),Units.finrank_modTorsion] at he
  change (H.toAddSubgroup.map (nsmulAddMonoidHom 3)).relIndex H.toAddSubgroup = _
  rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
  exact he

omit [NumberField K] in
theorem unitPower_noCube (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m) :
    (powMonoidHom 3 : Kˣ →* Kˣ).ker ⊓ (unitPower K m).range = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h, x, rfl⟩
  change ((integralUnits K x)^m)^3 = 1 at h
  rw [← pow_mul, ← map_pow, ← map_one (integralUnits K), (integralUnits_injective K).eq_iff] at h
  have hx : x ∈ Units.torsion K :=
    (CommGroup.mem_torsion x).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,h⟩)
  exact (show x ∈ (unitPower K m).ker from (unitPower_ker K m hm ht).symm ▸ hx)

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap K L))

omit [NumberField K] in
theorem integralUnits_mem (x : Kˣ) : x ∈ (integralUnits K).range ↔
    IsIntegral ℤ (x:K) ∧ IsIntegral ℤ ((x⁻¹:Kˣ):K) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨RingOfIntegers.isIntegral_coe (u:𝓞 K),RingOfIntegers.isIntegral_coe ((u⁻¹: (𝓞 K)ˣ):𝓞 K)⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨a,ha⟩ := (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mp hx
    obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mp hy
    have he : a*b = 1 := by
      apply RingOfIntegers.coe_injective
      rw [map_mul,ha,hb,map_one,Units.val_inv_eq_inv_val,mul_inv_cancel₀ x.ne_zero]
    exact ⟨⟨a,b,he,(mul_comm b a).trans he⟩,Units.ext ha⟩

theorem integralUnits_base (x : Kˣ) : ι x ∈ (integralUnits L).range ↔ x ∈ (integralUnits K).range := by
  rw [integralUnits_mem,integralUnits_mem,← map_inv]
  exact and_congr isIntegral_algebraMap_iff isIntegral_algebraMap_iff

theorem unitPower_base (m : ℕ) :
    (unitPower K m).range.map ι ≤ (unitPower L m).range := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := (integralUnits_base K (L:=L) (integralUnits K x)).mpr ⟨x,rfl⟩
  exact ⟨y,by change (integralUnits L y)^m = ι ((integralUnits K x)^m); rw [hy,map_pow]⟩

theorem unitPower_finite (m : ℕ) (hm : 0 < m) :
    (unitPower K m).range.relIndex (integralUnits K).range ≠ 0 := by
  have hi := SelmerRank.pow_rank_le_divisionQuotient (Additive (𝓞 K)ˣ) hm
  have h : (powMonoidHom (α:=(𝓞 K)ˣ) m).range.index ≠ 0 := by
    change (nsmulAddMonoidHom (α:=Additive (𝓞 K)ˣ) m).range.index ≠ 0
    let : Finite (SelmerRank.DivisionQuotient (Additive (𝓞 K)ˣ) m) := hi.1
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_pos.ne'
  rw [unitPower, show (powMonoidHom m).comp (integralUnits K) =
    (integralUnits K).comp (powMonoidHom m) by apply MonoidHom.ext; intro x; exact (map_pow (integralUnits K) x m).symm,
    ← MonoidHom.map_range, MonoidHom.range_eq_map (integralUnits K),
    relIndex_map_map_of_injective _ _ (integralUnits_injective K),relIndex_top_right]
  exact h

variable [IsGalois K L] (hL : Module.finrank K L = 3) (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
local notation "s" => CubicTameNorm.onUnits σ

include hL hσ in
theorem fixed_cube_index (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m)
    (ht' : Units.torsionOrder L ∣ m) :
    let X := (unitPower L m).range ⊓ (cyclicDiff s).ker
    (X.map (powMonoidHom 3)).relIndex X = 3 ^ Units.rank K := by
  intro X
  let H := (unitPower K m).range.map ι
  have h : H ≤ X := le_inf (unitPower_base K m)
    (by rw [onUnits_fixed hL σ hσ]; exact map_le_range _ _)
  have hp : (unitPower L m).range ≤ (integralUnits L).range := by
    rintro _ ⟨x,rfl⟩
    exact (integralUnits L).range.pow_mem ⟨x,rfl⟩ m
  have he : X ≤ (integralUnits K).range.map ι := by
    rintro z ⟨hz,hz'⟩
    rw [onUnits_fixed hL σ hσ] at hz'
    obtain ⟨x,rfl⟩ := hz'
    exact ⟨x,(integralUnits_base K x).mp (hp hz),rfl⟩
  have hinj : Function.Injective ι :=
    fun _ _ e => Units.ext ((algebraMap K L).injective (congrArg Units.val e))
  have hi : H.relIndex X ≠ 0 := by
    apply left_ne_zero_of_mul
    rw [relIndex_mul_relIndex _ _ _ h he,relIndex_map_map_of_injective _ _ hinj]
    exact unitPower_finite K m hm
  have hk : (powMonoidHom 3 : Lˣ →* Lˣ).ker ⊓ X = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ (show X ≤ (unitPower L m).range from inf_le_left)).trans
      (le_of_eq (unitPower_noCube L m hm ht')))
  rw [← cube_index_finite _ _ h hi hk]
  have hh : (powMonoidHom 3).comp ι = (ι).comp (powMonoidHom 3) := by
    apply MonoidHom.ext
    intro x
    exact (map_pow ι x 3).symm
  rw [show H = (unitPower K m).range.map ι from rfl,map_map,hh,← map_map,
    relIndex_map_map_of_injective _ _ hinj,unitPower_cube K m hm ht]

include hL in
theorem rank_cubic : Units.rank L = 3 * Units.rank K + 2 := by
  let : IsUnramifiedAtInfinitePlaces K L :=
    IsUnramifiedAtInfinitePlaces_of_odd_finrank (by rw [hL]; decide)
  have h := IsUnramifiedAtInfinitePlaces.card_infinitePlace K L
  have hp : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  rw [hL] at h
  unfold Units.rank
  omega

omit [NumberField K] [NumberField L] [IsGalois K L] in
theorem power_stable (m : ℕ) : (unitPower L m).range.map s ≤ (unitPower L m).range := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  have he : s (integralUnits L x) ∈ (integralUnits L).range := by
    rw [integralUnits_mem, ← map_inv]
    obtain ⟨ha,hb⟩ := (integralUnits_mem L _).mp ⟨x,rfl⟩
    exact ⟨ha.map (σ.toAlgHom.restrictScalars ℤ),hb.map (σ.toAlgHom.restrictScalars ℤ)⟩
  obtain ⟨y,hy⟩ := he
  exact ⟨y,by change (integralUnits L y)^m = s ((integralUnits L x)^m); rw [hy,map_pow]⟩

include hL hσ in
theorem unit_ratio (U : Subgroup Lˣ) (hU : U ≤ (integralUnits L).range)
    (hi : U.relIndex (integralUnits L).range ≠ 0) (hs : U.map s ≤ U) :
    unitIndex U (cyclicNorm s) (cyclicDiff s) ≠ 0 ∧
    unitIndex U (cyclicDiff s) (cyclicNorm s) = 3 * unitIndex U (cyclicNorm s) (cyclicDiff s) := by
  let m := (U.relIndex (integralUnits L).range).factorial * Units.torsionOrder K * Units.torsionOrder L
  have hm : 0 < m := mul_pos (mul_pos (Nat.factorial_pos _) (Units.torsionOrder_pos K))
    (Units.torsionOrder_pos L)
  have hk : Units.torsionOrder K ∣ m := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hl : Units.torsionOrder L ∣ m := dvd_mul_left _ _
  let P := (unitPower L m).range
  have h : P ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact (pow_mem_of_relIndex_ne_zero_of_dvd hi (a:=integralUnits L x) ⟨x,rfl⟩
      (fun n hn he => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_factorial hn he) _) _)).1
  have hp : P.relIndex U ≠ 0 :=
    left_ne_zero_of_mul ((relIndex_mul_relIndex P U _ h hU).trans_ne (unitPower_finite L m hm))
  have ht := onUnits_three hL σ
  have hf := unit_ratio_free P s (power_stable K σ m) ht (unitPower_noCube L m hm hl)
    (Units.rank K) ((unitPower_cube L m hm hl).trans (by rw [rank_cubic K hL]))
    (fixed_cube_index K hL σ hσ m hm hk hl)
  have hn (V : Subgroup Lˣ) (hv : V.map s ≤ V) : V.map (cyclicNorm s) ≤ V ⊓ (cyclicDiff s).ker := by
    refine le_inf ?_ ((map_le_range _ _).trans (norm_fixed s ht))
    rintro _ ⟨x,hx,rfl⟩
    exact V.mul_mem (V.mul_mem hx (hv ⟨x,hx,rfl⟩)) (hv ⟨_,hv ⟨x,hx,rfl⟩,rfl⟩)
  have hd (V : Subgroup Lˣ) (hv : V.map s ≤ V) : V.map (cyclicDiff s) ≤ V ⊓ (cyclicNorm s).ker := by
    refine le_inf ?_ ((map_le_range _ _).trans (difference_killed s ht))
    rintro _ ⟨x,hx,rfl⟩
    exact V.div_mem (hv ⟨x,hx,rfl⟩) hx
  exact unit_ratio_transfer P U h hp _ _ (hn U hs) (hd U hs)
    (hn P (power_stable K σ m)) (hd P (power_stable K σ m)) hf.1 hf.2

end Field

end SelmerRank.CubicNormIndex
