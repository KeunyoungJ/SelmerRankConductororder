import SelmerRank.HigherQuadraticUnits
import SelmerRank.HigherHilbertExtension

/-! Unit power lattices and their fixed subgroups in degree two. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Subgroup SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable (K : Type) [Field K] [NumberField K]

theorem square_index_equiv {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) :
    (nsmulAddMonoidHom (α:=H) 2).range.index = (nsmulAddMonoidHom (α:=G) 2).range.index := by
  rw [← AddSubgroup.index_map_equiv _ e, AddEquiv.map_range_nsmulAddMonoidHom]

theorem unitPower_square (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m) :
    ((unitPower K m).range.map (powMonoidHom 2)).relIndex (unitPower K m).range =
      2 ^ Units.rank K := by
  let e := QuotientGroup.quotientKerEquivRange (unitPower K m)
  have h := unitPower_ker K m hm ht
  let f : ((𝓞 K)ˣ ⧸ Units.torsion K) ≃* (unitPower K m).range := h ▸ e
  let H := (unitPower K m).range
  let g : Additive ((𝓞 K)ˣ ⧸ Units.torsion K) ≃+ H.toAddSubgroup := f.toAdditive
  have he := @square_index_equiv (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)) H.toAddSubgroup _ _ g
  rw [AddSubgroup.index_range_nsmul (Additive ((𝓞 K)ˣ ⧸ Units.torsion K)),Units.finrank_modTorsion] at he
  change (H.toAddSubgroup.map (nsmulAddMonoidHom 2)).relIndex H.toAddSubgroup = _
  rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
  exact he

omit [NumberField K] in
theorem unitPower_noSquare (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m) :
    (powMonoidHom 2 : Kˣ →* Kˣ).ker ⊓ (unitPower K m).range = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h, x, rfl⟩
  change ((integralUnits K x)^m)^2 = 1 at h
  rw [← pow_mul, ← map_pow, ← map_one (integralUnits K), (integralUnits_injective K).eq_iff] at h
  have hx : x ∈ Units.torsion K :=
    (CommGroup.mem_torsion x).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,h⟩)
  exact (show x ∈ (unitPower K m).ker from (unitPower_ker K m hm ht).symm ▸ hx)

omit [NumberField K] in
/-- Compatibility name for the square kernel on the unit power lattice. -/
theorem unitPower_noCube (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m) :
    (powMonoidHom 2 : Kˣ →* Kˣ).ker ⊓ (unitPower K m).range = ⊥ :=
  unitPower_noSquare K m hm ht

variable (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap K L))

include hσ in
theorem quadratic_units_fixed :
    (hilbertDiff d h σ).ker = (ι).range := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_range]
  constructor
  · intro he
    have hx : σ x.val / x.val = 1 := (hilbert_diff_value _ _ _ _).symm.trans (congrArg Units.val he)
    obtain ⟨a,ha⟩ := hilbert_fixed_field d h σ hσ x.val ((div_eq_one_iff_eq x.ne_zero).mp hx)
    exact ⟨Units.mk0 a (fun e => x.ne_zero (ha.symm.trans (by rw [e,map_zero]))),Units.ext ha⟩
  · rintro ⟨a,rfl⟩
    apply Units.ext
    rw [hilbert_diff_value]
    change σ (algebraMap K L a.val) / algebraMap K L a.val = 1
    rw [σ.commutes,div_self ((map_ne_zero_iff _ (algebraMap K L).injective).mpr a.ne_zero)]

variable [NumberField (QuadraticField d h)]

include hσ in
theorem fixed_square_index (m : ℕ) (hm : 0 < m) (ht : Units.torsionOrder K ∣ m)
    (ht' : Units.torsionOrder L ∣ m) :
    let X := (unitPower L m).range ⊓ (hilbertDiff d h σ).ker
    (X.map (powMonoidHom 2)).relIndex X = 2 ^ Units.rank K := by
  intro X
  let H := (unitPower K m).range.map ι
  have hH : H ≤ X := le_inf (unitPower_base K m)
    (by rw [quadratic_units_fixed K d h σ hσ]; exact map_le_range _ _)
  have hp : (unitPower L m).range ≤ (integralUnits L).range := by
    rintro _ ⟨x,rfl⟩
    exact (integralUnits L).range.pow_mem ⟨x,rfl⟩ m
  have he : X ≤ (integralUnits K).range.map ι := by
    rintro z ⟨hz,hz'⟩
    rw [quadratic_units_fixed K d h σ hσ] at hz'
    obtain ⟨x,rfl⟩ := hz'
    exact ⟨x,(integralUnits_base K x).mp (hp hz),rfl⟩
  have hinj : Function.Injective ι :=
    fun _ _ e => Units.ext ((algebraMap K L).injective (congrArg Units.val e))
  have hi : H.relIndex X ≠ 0 := by
    apply left_ne_zero_of_mul
    rw [relIndex_mul_relIndex _ _ _ hH he,relIndex_map_map_of_injective _ _ hinj]
    exact unitPower_finite K m hm
  have hk : (powMonoidHom 2 : Lˣ →* Lˣ).ker ⊓ X = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ (show X ≤ (unitPower L m).range from inf_le_left)).trans
      (le_of_eq (unitPower_noSquare L m hm ht')))
  rw [← square_index_finite _ _ hH hi hk]
  have hh : (powMonoidHom 2).comp ι = (ι).comp (powMonoidHom 2) := by
    apply MonoidHom.ext
    intro x
    exact (map_pow ι x 2).symm
  rw [show H = (unitPower K m).range.map ι from rfl,map_map,hh,← map_map,
    relIndex_map_map_of_injective _ _ hinj,unitPower_square K m hm ht]

theorem quadratic_rank :
    Units.rank L + ({w : InfinitePlace K | w.IsUnramifiedIn L} : Finset _)ᶜ.card =
      2 * Units.rank K + 1 := by
  have he := InfinitePlace.card_eq_card_isUnramifiedIn K L
  rw [quadraticField_finrank d h] at he
  have h₀ := Finset.card_add_card_compl ({w : InfinitePlace K | w.IsUnramifiedIn L} : Finset _)
  have hp : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  unfold Units.rank
  omega
include hσ in
theorem quadratic_unit_ratios (U : Subgroup Lˣ) (hU : U ≤ (integralUnits L).range)
    (hi : U.relIndex (integralUnits L).range ≠ 0)
    (hs : U.map (Units.map σ.toRingEquiv.toMonoidHom) ≤ U) :
    unitIndex U (hilbertNorm d h σ) (hilbertDiff d h σ) ≠ 0 ∧
      2 * unitIndex U (hilbertNorm d h σ) (hilbertDiff d h σ) =
        2 ^ ({w : InfinitePlace K | w.IsUnramifiedIn L} : Finset _)ᶜ.card *
          unitIndex U (hilbertDiff d h σ) (hilbertNorm d h σ) := by
  let m := (U.relIndex (integralUnits L).range).factorial * Units.torsionOrder K * Units.torsionOrder L
  have hm : 0 < m := mul_pos (mul_pos (Nat.factorial_pos _) (Units.torsionOrder_pos K))
    (Units.torsionOrder_pos L)
  have hk : Units.torsionOrder K ∣ m := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hl : Units.torsionOrder L ∣ m := dvd_mul_left _ _
  let P := (unitPower L m).range
  have hP : P ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact (pow_mem_of_relIndex_ne_zero_of_dvd hi (a:=integralUnits L x) ⟨x,rfl⟩
      (fun n hn he => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_factorial hn he) _) _)).1
  have hp : P.relIndex U ≠ 0 :=
    left_ne_zero_of_mul ((relIndex_mul_relIndex P U _ hP hU).trans_ne (unitPower_finite L m hm))
  let s := Units.map σ.toRingEquiv.toMonoidHom
  let N := hilbertNorm d h σ
  let D := hilbertDiff d h σ
  have h₁ (V : Subgroup Lˣ) (hv : V.map s ≤ V) : V.map N ≤ V ⊓ D.ker := by
    refine le_inf ?_ ((map_le_range _ _).trans (hilbert_norm_fixed d h σ hσ))
    rintro _ ⟨x,hx,rfl⟩
    exact V.mul_mem hx (hv ⟨x,hx,rfl⟩)
  have h₂ (V : Subgroup Lˣ) (hv : V.map s ≤ V) : V.map D ≤ V ⊓ N.ker := by
    refine le_inf ?_ ((map_le_range _ _).trans (hilbert_norm_kernel d h σ hσ).le)
    rintro _ ⟨x,hx,rfl⟩
    exact V.div_mem (hv ⟨x,hx,rfl⟩) hx
  have ha (x : Lˣ) (hx : x ∈ D.ker) : N x = x^2 := by
    have he : s x / x = 1 := hx
    change x * s x = x^2
    rw [div_eq_one.mp he,pow_two]
  have hb (x : Lˣ) (hx : x ∈ N.ker) : D x = (x^2)⁻¹ := by
    have he : x*s x = 1 := hx
    change s x / x = (x^2)⁻¹
    rw [eq_inv_of_mul_eq_one_right he,div_eq_mul_inv,←inv_pow,pow_two]
  have hps : P.map s ≤ P := power_stable K σ m
  obtain ⟨h₃,h₄⟩ := quadratic_unit_index P N D (h₁ P hps) (h₂ P hps) ha hb
    (unitPower_noSquare L m hm hl) _ _ (unitPower_square L m hm hl)
    (fixed_square_index K d h σ hσ m hm hk hl)
  have a := unit_index_compare P U hP N D (h₁ U hs) (h₁ P hps)
  have b := unit_index_compare P U hP D N (h₂ U hs) (h₂ P hps)
  have hx := index_factor N P U hP
  have hy := index_factor D P U hP
  rw [inf_comm N.ker] at hx
  rw [inf_comm D.ker] at hy
  have he := a.symm.trans_ne (mul_ne_zero (mul_ne_zero h₃ (left_ne_zero_of_mul (hy.trans_ne hp)))
    (left_ne_zero_of_mul (hx.trans_ne hp)))
  refine ⟨left_ne_zero_of_mul he,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp)
  change 2 * unitIndex U N D * P.relIndex U = _ * unitIndex U D N * P.relIndex U
  rw [mul_assoc,←a,mul_assoc (2 ^ ({w : InfinitePlace K | w.IsUnramifiedIn L} : Finset _)ᶜ.card),←b]
  have hq := congrArg (fun t : ℕ => 2 ^ t) (quadratic_rank K d h)
  rw [pow_add,pow_add,pow_one,two_mul,pow_add] at hq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^Units.rank L by positivity)
  have h₅ : 2^Units.rank L * 2 * unitIndex P N D =
      2 ^ ({w : InfinitePlace K | w.IsUnramifiedIn L} : Finset _)ᶜ.card * (2^Units.rank L * unitIndex P D N) := by
    rw [mul_comm (2^Units.rank L) 2,mul_assoc,h₄,sq,←mul_assoc,mul_comm 2,←hq]
    ac_rfl
  calc
    _ = 2 ^ Units.rank L * 2 * unitIndex P N D * P.relIndex (U ⊓ D.ker) * P.relIndex (U ⊓ N.ker) := by ac_rfl
    _ = _ := by rw [h₅]; ac_rfl
end SelmerRank.HigherRecord

