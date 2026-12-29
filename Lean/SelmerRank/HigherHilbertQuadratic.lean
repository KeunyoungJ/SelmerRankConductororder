import SelmerRank.HigherHilbertAnti
import SelmerRank.HigherHilbertCompact
import SelmerRank.HigherHilbertPower

/-! The quadratic norm index for an integral nonsquare parameter
over any finite completion, including residue characteristic two. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
    (hd : localValuation v d.val ≤ 1) (n : ℕ) (hn : localNatOrder v (2:LocalIntegers v) < n)
local notation "F" => LocalField v
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
local notation "w" => localValuation v
local notation "T" => residueThreshold
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "P" => hilbertSmall v d h hd n hn
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F L))
local notation "N" => hilbertNorm d h σ
local notation "D" => hilbertDiff d h σ

local notation "π" => (j) (finiteUnitsMap v (globalUniformizer v))

theorem hilbert_uniformizer_fixed : (D) π = 1 := by
  apply Units.ext
  rw [hilbert_diff_value]
  change σ (i _) / i _ = 1
  rw [σ.commutes,div_self ((map_ne_zero_iff _ (i).injective).mpr (finiteUnitsMap v
    (globalUniformizer v)).ne_zero)]

theorem hilbert_uniformizer_norm : (N) π = (π)^2 := by
  apply Units.ext
  change i _ * σ (i _) = _
  rw [σ.commutes,Units.val_pow_eq_pow_val,pow_two]
  rfl

include hσ in
theorem hilbert_uniformizer_disjoint (m : ℤ) (hm : (π)^m ∈ P) : m = 0 := by
  have hu : (π)^m ∈ P ⊓ (D).ker := by
    refine ⟨hm,MonoidHom.mem_ker.mpr ?_⟩
    rw [map_zpow,hilbert_uniformizer_fixed v d h σ,one_zpow]
  rw [hilbert_small_fixed v d h σ hσ hd n hn] at hu
  obtain ⟨x,hx,he⟩ := hu
  rw [←map_zpow] at he
  have h₁ := hilbert_scalar_embedding v d h he
  have h₂ := hilbert_one_near v n (by omega) _ hx
  rw [h₁,hilbert_uniformizer_value,←WithZero.exp_zero,WithZero.exp_injective.eq_iff] at h₂
  omega

include hσ hd hn in
theorem hilbert_integral_index : (quadraticNorms d).index = 2 := by
  have hf := hilbert_uniformizer_disjoint v d h σ hσ hd n hn
  have hp : orderOf π = 0 := by
    rw [orderOf_eq_zero_iff']
    intro m hm he
    have hh := hf m (by rw [zpow_natCast,he]; exact one_mem _)
    omega
  have hh : (P).map N ≤ P ⊓ (D).ker := by
    rw [hilbert_small_norm v d h σ hσ hd n hn,hilbert_small_fixed v d h σ hσ hd n hn]
    apply Subgroup.map_mono
    intro x hx
    exact (show w (x.val-1) ≤ T (n+e) from hx).trans (residueThreshold_antitone (by omega))
  have hq : (P).map D ≤ P ⊓ (N).ker := by
    intro z hz
    obtain ⟨x,hx,he⟩ := (hilbert_cayley_image v d h σ hσ hd n hn _).mp hz
    rw [←he]
    exact hilbert_cayley_mem v d h σ hσ hd n hn x (hx.trans (residueThreshold_antitone (by omega)))
  rw [hilbert_norm_index d h σ hσ]
  exact hilbert_power_transfer P N D π hf hp (hilbert_uniformizer_fixed v d h σ)
    (hilbert_uniformizer_norm v d h σ) hh hq (hilbert_finite_index v d h hd n hn)
    (hilbert_norm_fixed d h σ hσ) (hilbert_norm_kernel d h σ hσ)
    ((hilbert_small_norm_index v d h σ hσ hd n hn).trans
      (hilbert_small_diff_index v d h σ hσ hd n hn).symm)

include h in
theorem hilbert_nonsplit_index : (quadraticNorms d).index = 2 := by
  let m := max 0 (w d.val).log
  let u := (finiteUnitsMap v (globalUniformizer v))^m
  let z := d*u^2
  have hz : w z.val ≤ 1 := by
    unfold z u
    rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr d.ne_zero),hilbert_uniformizer_value,
      ←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_le_exp,
      nsmul_eq_mul,Nat.cast_ofNat]
    unfold m
    omega
  have hn : ∀ x : F, x^2 ≠ z.val := by
    intro x he
    apply h (x/u.val)
    rw [div_pow,div_eq_iff (pow_ne_zero _ u.ne_zero)]
    exact he
  obtain ⟨τ,hτ⟩ := hilbert_nontrivial_aut z hn
  have hf := hilbert_integral_index v z hn τ hτ hz (e+1) (by omega)
  rw [show z = d*u^2 from rfl,quadraticNorms_square_mul] at hf
  exact hf
end SelmerRank.HigherRecord

