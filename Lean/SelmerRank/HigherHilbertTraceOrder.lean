import SelmerRank.HigherHilbertLocalOrder

/-! Finite unit fibers of the valuation on the trace quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
    (hd : localValuation v d.val ≤ 1) (n : ℕ) (hn : localNatOrder v (2:LocalIntegers v) < n)
local notation "F" => LocalField v
local notation "E" => QuadraticField d h
local notation "i" => algebraMap F E
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))
local notation "U" => hilbertTrace v d h hd n hn
local notation "N" => quadraticNormValue d h σ hσ
local notation "w" => localValuation v
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "π" => (j) (finiteUnitsMap v (globalUniformizer v))

def localOrder : Fˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (-(w x.val).log)
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul,map_mul,WithZero.log_mul ((w).ne_zero_iff.mpr a.ne_zero)
      ((w).ne_zero_iff.mpr b.ne_zero),neg_add_rev,add_comm]
    rfl

include hσ in
theorem local_norm_order_uniformizer (k : ℤ) :
    (localOrder v ((N) (π^k))).toAdd = 2*k := by
  rw [←map_zpow,quadratic_norm_base]
  change -(w _).log = _
  rw [Units.val_pow_eq_pow_val,map_pow,hilbert_uniformizer_value,←WithZero.exp_nsmul,
    WithZero.log_exp]
  simp

include hσ in
theorem trace_order_zero : U ≤ ((localOrder v).comp (N)).ker := by
  intro x hx
  have ht : hilbertNorm d h σ x ∈ U ⊓ (hilbertDiff d h σ).ker := by
    rw [←hilbert_trace_norm v d h σ hσ hd n hn]
    exact ⟨x,hx,rfl⟩
  rw [hilbert_trace_fixed v d h σ hσ hd n hn] at ht
  obtain ⟨b,hb,he⟩ := ht
  have h' : (N) x = b := quadratic_base_injective d h ((quadratic_norm_value d h σ hσ x).trans he.symm)
  apply MonoidHom.mem_ker.mpr
  rw [MonoidHom.comp_apply,h']
  change Multiplicative.ofAdd (-(w b.val).log) = 1
  rw [hilbert_one_near v (n+e) (by omega) b.val hb,WithZero.log_one,neg_zero]
  rfl

theorem trace_index_finite :
    ((U) ⊔ Subgroup.zpowers π).index ≠ 0 := by
  have hl : hilbertSmall v d h hd (n+e) (by omega) ≤ U := by
    rintro x ⟨a,b,ha,hb,hx⟩
    exact ⟨a,b,ha.trans (residueThreshold_antitone (by omega)),hb.trans (residueThreshold_antitone (by omega)),
      ((w).map_sub _ _).trans (max_le ha hb),hx⟩
  intro hz
  have hh := index_dvd_of_le (sup_le_sup_right hl (Subgroup.zpowers π))
  rw [hz] at hh
  exact hilbert_finite_index v d h hd (n+e) (by omega) (Nat.eq_zero_of_zero_dvd hh)

include hσ in
theorem trace_zero_finite :
    Finite (QuotientGroup.lift U ((localOrder v).comp (N))
      (trace_order_zero v d h σ hσ hd n hn)).ker := by
  let D := U ⊔ Subgroup.zpowers π
  let p : Eˣ →* Eˣ ⧸ U := QuotientGroup.mk' U
  let q := QuotientGroup.lift U ((localOrder v).comp (N))
    (trace_order_zero v d h σ hσ hd n hn)
  let : Finite (Eˣ ⧸ D) := Nat.finite_of_card_ne_zero (trace_index_finite v d h hd n hn)
  let f := QuotientGroup.lift U (QuotientGroup.mk' D) (show U ≤ (QuotientGroup.mk' D).ker from
    fun x hx => (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left hx))
  apply Finite.of_injective (f ∘ q.ker.subtype)
  intro a b hab
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective U a.val
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective U b.val
  have h₀ : x/y ∈ D := QuotientGroup.eq_iff_div_mem.mp
    (by change f (p x) = f (p y)
        rw [show p x = a.val from hx,show p y = b.val from hy]
        exact hab)
  have hp : x/y ∈ ((localOrder v).comp (N)).ker := by
    change q (p (x/y)) = 1
    rw [map_div,map_div,show p x = a.val from hx,show p y = b.val from hy,
      show q a.val = 1 from a.property,show q b.val = 1 from b.property,div_self']
  obtain ⟨t,ht,_,⟨k,rfl⟩,he⟩ := Subgroup.mem_sup.mp h₀
  have h' : k = 0 := by
    have h₁ := trace_order_zero v d h σ hσ hd n hn ht
    have h₂ := MonoidHom.mem_ker.mp hp
    rw [←he,map_mul,MonoidHom.mem_ker.mp h₁,one_mul] at h₂
    have h₃ := local_norm_order_uniformizer v d h σ hσ k
    change ((localOrder v).comp (N) (π^k)).toAdd = _ at h₃
    rw [h₂] at h₃
    change 0 = _ at h₃
    omega
  apply Subtype.ext
  rw [←hx,←hy]
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [←he,h']
  change t * (π^ (0:ℤ)) ∈ U
  rw [zpow_zero,mul_one]
  exact ht

end SelmerRank.HigherRecord

