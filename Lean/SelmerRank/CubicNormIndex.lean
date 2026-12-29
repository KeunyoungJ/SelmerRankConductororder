import SelmerRank.CubicTameNorm
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Order

/-!
Relative indices in the cyclic norm problem. We compare the global norm kernel
with the index of norms on divisors with residue data, using only finite-index
arguments. Neither the source nor the target has to be finite.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Subgroup
open scoped Classical

namespace SelmerRank.CubicNormIndex
variable {A D : Type} [CommGroup A] [CommGroup D]

/-- Separate the part in the kernel from the part in the image. -/
theorem index_factor (f : A →* D) (H K : Subgroup A) (h : H ≤ K) :
    H.relIndex (f.ker ⊓ K) * (H.map f).relIndex (K.map f) = H.relIndex K := by
  rw [←relIndex_comap,comap_map_eq]
  have he := relIndex_inf_mul_relIndex H (H ⊔ f.ker) K
  rw [inf_of_le_left (show H ≤ H ⊔ f.ker from le_sup_left),
    sup_inf_assoc_of_le _ h,relIndex_sup_left] at he
  exact he

theorem index_factor_top (s : D →* D) (I : Subgroup D) :
    I.relIndex s.ker * (I.map s).relIndex s.range = I.index := by
  simpa only [inf_top_eq,Subgroup.map_top,relIndex_top_right] using index_factor s I ⊤ le_top

/-- A commuting square identifies the two relative indices by pulling back
to the same pair of subgroups of A. -/
theorem square_index (f : A →* D) (s : A →* A) (t : D →* D)
    (h : f.comp s = t.comp f) :
    (f.ker.map s).relIndex (f.ker ⊓ s.range) =
      (s.ker.map f).relIndex (f.range ⊓ t.ker) := by
  rw [inf_comm,←map_comap_eq s,←map_comap_eq f,←relIndex_comap,←relIndex_comap,
    comap_map_eq,comap_map_eq,MonoidHom.comap_ker,MonoidHom.comap_ker,h,sup_comm]

theorem map_inf_comap (f : A →* D) (H : Subgroup A) (K : Subgroup D) :
    (H ⊓ K.comap f).map f = H.map f ⊓ K := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,h⟩
  · rintro ⟨⟨y,hy,rfl⟩,h⟩
    exact ⟨y,⟨hy,h⟩,rfl⟩

theorem index_diamond (J H P T : Subgroup D) (hJ : J ≤ H) (hP : P ≤ T)
    (hH : H ≤ T) :
    (H ⊔ P).relIndex T * J.relIndex P = H.relIndex T * J.relIndex (H ⊓ P) := by
  have h₁ := relIndex_mul_relIndex H (H ⊔ P) T le_sup_left (sup_le hH hP)
  rw [relIndex_sup_left] at h₁
  have h₂ := relIndex_inf_mul_relIndex J H P
  rw [inf_of_le_left hJ] at h₂
  rw [←h₂,←h₁]
  ac_rfl

/-- Cancellation on a finite quotient. The formula compares norms and
differences on the full group with their restrictions to I. -/
theorem finite_index_balance (I : Subgroup D) (hi : I.index ≠ 0)
    (n d : D →* D) (hex : n.ker = d.range) (hI : I.map d ≤ I) :
    I.relIndex d.ker * (I.map d).relIndex (I ⊓ n.ker) =
      (I.map n).relIndex n.range := by
  have hn := index_factor_top n I
  have hd := index_factor_top d I
  have hpos : 0 < I.relIndex n.ker := Nat.pos_of_ne_zero
    (fun hz => hi (by rw [←hn,hz,zero_mul]))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h := relIndex_inf_mul_relIndex (I.map d) I n.ker
  rw [inf_of_le_left hI,hex] at h
  rw [hex] at hn ⊢
  rw [mul_assoc,h,hd,mul_comm,hn]

/-- When N is the norm and d the difference this gives the order of Tate H⁰.
Interchanging the arguments gives the order of H¹. -/
def unitIndex (U : Subgroup A) (N d : A →* A) : ℕ :=
  (U.map N).relIndex (U ⊓ d.ker)

/-- The norm index on fixed divisors modulo the image of fixed elements. -/
def quotientIndex (f : A →* D) (d : A →* A) (n δ : D →* D) : ℕ :=
  (d.ker.map f ⊔ n.range).relIndex δ.ker

/-- Fixed elements whose image is a norm, modulo norms from A. -/
def obstructionIndex (f : A →* D) (N d : A →* A) (n : D →* D) : ℕ :=
  N.range.relIndex (d.ker ⊓ n.range.comap f)

variable (f : A →* D) (N d : A →* A) (n δ : D →* D)
variable (hi : f.range.index ≠ 0)
  (hn : f.comp N = n.comp f) (hd : f.comp d = δ.comp f)
  (hN : N.range ≤ d.ker) (hn' : n.range ≤ δ.ker)
  (hex : N.ker = d.range) (hex' : n.ker = δ.range)

include hd in
theorem fixed_map : d.ker.map f ≤ δ.ker := by
  rw [map_le_iff_le_comap,MonoidHom.comap_ker,←hd,←MonoidHom.comap_ker]
  intro x hx
  change f (d x) = 1
  rw [show d x = 1 from hx,map_one]

include hn hN in
theorem norm_range_le : N.range ≤ d.ker ⊓ n.range.comap f := by
  apply le_inf hN
  rw [←map_le_iff_le_comap,MonoidHom.map_range,hn,←MonoidHom.map_range]
  exact map_le_range _ _

include hd hex in
theorem fixed_index :
    unitIndex f.ker d N * f.range.relIndex δ.ker = (d.ker.map f).relIndex δ.ker := by
  rw [unitIndex,hex,square_index f d δ hd]
  have h := relIndex_inf_mul_relIndex (d.ker.map f) f.range δ.ker
  rwa [inf_of_le_left (map_le_range _ _)] at h

include hn hN in
theorem obstruction_factor :
    N.range.relIndex (f.ker ⊓ d.ker) *
      (f.range.map n).relIndex (d.ker.map f ⊓ n.range) = obstructionIndex f N d n := by
  have h := index_factor f N.range _ (norm_range_le f N d n hn hN)
  have hle : f.ker ⊓ d.ker ≤ n.range.comap f := by
    intro x hx
    change f x ∈ n.range
    rw [show f x = 1 from hx.1]
    exact one_mem _
  rw [←inf_assoc,inf_of_le_left hle,MonoidHom.map_range,hn,←MonoidHom.map_range,
    map_inf_comap] at h
  exact h

include hN in
theorem unit_factor :
    (f.ker.map N).relIndex (f.ker ⊓ N.range) * N.range.relIndex (f.ker ⊓ d.ker) =
      unitIndex f.ker N d := by
  have h := relIndex_inf_mul_relIndex (f.ker.map N) N.range (f.ker ⊓ d.ker)
  rwa [inf_left_comm,inf_of_le_left hN,inf_of_le_left (map_le_range _ _)] at h

include hi hn hd hN hn' hex hex' in
theorem quotient_factor :
    quotientIndex f d n δ * (f.ker.map N).relIndex (f.ker ⊓ N.range) =
      unitIndex f.ker d N * (f.range.map n).relIndex (d.ker.map f ⊓ n.range) := by
  have hle : f.range.map δ ≤ f.range := by
    rw [MonoidHom.map_range,←hd,←MonoidHom.map_range]
    exact map_le_range _ _
  have hbal := finite_index_balance f.range hi n δ hex' hle
  have hpos : 0 < f.range.relIndex δ.ker := Nat.pos_of_ne_zero
    (fun hz => hi (by rw [← index_factor_top δ f.range,hz,zero_mul]))
  have hsub : f.range.map n ≤ d.ker.map f := by
    rw [MonoidHom.map_range,←hn,←MonoidHom.map_range]
    exact Subgroup.map_mono hN
  have h := index_diamond _ _ _ _ hsub hn' (fixed_map f d δ hd)
  rw [←fixed_index f N d δ hd hex,←hbal] at h
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [square_index f N n hn,quotientIndex,hex,MonoidHom.map_range,hd,←MonoidHom.map_range]
  exact (show _ = _ by ac_rfl).trans (h.trans (by ac_rfl))

include hi hn hd hN hn' hex hex' in
/-- Relative-index identity for an equivariant homomorphism of cyclic modules.
The two exactness hypotheses are Hilbert 90 on the source and the calculation
of the norm kernel on each divisor factor on the target. -/
theorem ratio :
    quotientIndex f d n δ * unitIndex f.ker N d =
      obstructionIndex f N d n * unitIndex f.ker d N := by
  rw [←unit_factor f N d hN,←obstruction_factor f N d n hn hN,
    ←mul_assoc,quotient_factor f N d n δ hi hn hd hN hn' hex hex']
  ac_rfl

include hi hd hex in
theorem quotient_pos (hU : unitIndex f.ker d N ≠ 0) :
    0 < quotientIndex f d n δ := by
  have hpos : f.range.relIndex δ.ker ≠ 0 :=
    fun hz => hi (by rw [← index_factor_top δ f.range,hz,zero_mul])
  exact Nat.pos_of_ne_zero fun hz => (mul_ne_zero hU hpos)
    ((fixed_index f N d δ hd hex).trans (relIndex_eq_zero_of_le_left le_sup_left hz))

include hi hn hd hN hn' hex hex' in
theorem index_eq_of_units (hV : unitIndex f.ker N d ≠ 0)
    (hU : unitIndex f.ker d N = 3 * unitIndex f.ker N d) :
    quotientIndex f d n δ = 3 * obstructionIndex f N d n := by
  have h := ratio f N d n δ hi hn hd hN hn' hex hex'
  rw [hU] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hV) (h.trans (by ac_rfl))

include hi hn hd hN hn' hex hex' in
/-- Only an upper bound for the global index is needed. Positivity follows
from finiteness of the cokernel and the two unit indices. -/
theorem norm_of_index_le_three (hV : unitIndex f.ker N d ≠ 0)
    (hU : unitIndex f.ker d N = 3 * unitIndex f.ker N d)
    (hQ : quotientIndex f d n δ ≤ 3) :
    d.ker ⊓ n.range.comap f = N.range := by
  have hne := hU.trans_ne (mul_ne_zero (by decide) hV)
  have hpos := quotient_pos f N d n δ hi hd hex hne
  have h := index_eq_of_units f N d n δ hi hn hd hN hn' hex hex' hV hU
  have hB : obstructionIndex f N d n = 1 := by omega
  exact le_antisymm (relIndex_eq_one.mp hB) (norm_range_le f N d n hn hN)

section Cyclic

def cyclicNorm (s : A →* A) : A →* A where
  toFun x := x * s x * s (s x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul]; ac_rfl

def cyclicDiff (s : A →* A) : A →* A where
  toFun x := s x / x
  map_one' := by simp
  map_mul' x y := by rw [map_mul,div_mul_div_comm]

theorem norm_fixed (s : A →* A) (hs : ∀ x, s (s (s x)) = x) :
    (cyclicNorm s).range ≤ (cyclicDiff s).ker := by
  rintro _ ⟨x,rfl⟩
  change s (x*s x*s (s x)) / (x*s x*s (s x)) = 1
  rw [div_eq_one,map_mul,map_mul,hs]
  ac_rfl

theorem difference_killed (s : A →* A) (hs : ∀ x, s (s (s x)) = x) :
    (cyclicDiff s).range ≤ (cyclicNorm s).ker := by
  rintro _ ⟨x,rfl⟩
  change s x / x * s (s x / x) * s (s (s x / x)) = 1
  rw [map_div,map_div,hs,mul_comm (s x/x),div_mul_div_cancel,div_mul_div_cancel,div_self']

theorem norm_commute (s : A →* A) (t : D →* D)
    (h : ∀ x, f (s x) = t (f x)) : f.comp (cyclicNorm s) = (cyclicNorm t).comp f := by
  ext x
  change f (x*s x*s (s x)) = f x * t (f x) * t (t (f x))
  rw [map_mul,map_mul,h,h,h]

theorem diff_commute (s : A →* A) (t : D →* D)
    (h : ∀ x, f (s x) = t (f x)) : f.comp (cyclicDiff s) = (cyclicDiff t).comp f := by
  ext x
  change f (s x/x) = t (f x)/f x
  rw [map_div,h]

end Cyclic

section Field
open CubicTameNorm
open scoped NumberField
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] (hL : Module.finrank K L = 3) (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
local notation "s" => onUnits σ

include hL in
theorem onUnits_three (x : Lˣ) : s (s (s x)) = x := by
  apply Units.ext
  change (σ^3) x = _
  rw [sigma_three hL]
  rfl

include hL hσ in
theorem onUnits_norm (x : Lˣ) :
    ↑(cyclicNorm s x) = algebraMap K L (Algebra.norm K (x:L)) :=
  (cyclic_norm hL σ hσ x).symm

include hL hσ in
/-- Mathlib's Hilbert 90 supplies precisely the needed source exactness. -/
theorem onUnits_exact : (cyclicNorm s).ker = (cyclicDiff s).range := by
  refine le_antisymm ?_ (difference_killed s (onUnits_three hL σ))
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hz : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,orderOf_eq_prime (sigma_three hL σ) hσ,
      IsGalois.card_aut_eq_finrank,hL]
  have hg (τ : L ≃ₐ[K] L) : τ ∈ Subgroup.zpowers σ := by rw [hz]; trivial
  have : IsCyclic (L ≃ₐ[K] L) := ⟨σ,fun τ => Subgroup.mem_zpowers_iff.mp (hg τ)⟩
  intro x hx
  have hx' : Algebra.norm K (x:L) = 1 := by
    apply (algebraMap K L).injective
    rw [←onUnits_norm hL σ hσ,map_one,show cyclicNorm s x = 1 from hx]
    rfl
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg hx'
  refine ⟨y⁻¹,Units.ext ?_⟩
  change ↑(s y⁻¹ / y⁻¹) = (x:L)
  rw [map_inv,inv_div_inv,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val]
  exact (div_eq_mul_inv _ _).symm.trans hy

include hL hσ in
theorem onUnits_fixed :
    (cyclicDiff s).ker = (Units.map (algebraMap K L).toMonoidHom).range := by
  ext x
  change s x / x = 1 ↔ _
  rw [div_eq_one]
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := fixed_element hL σ hσ x (congrArg Units.val hx)
    have hn : a ≠ 0 := by
      intro h
      rw [h,map_zero] at ha
      exact x.ne_zero ha.symm
    exact ⟨Units.mk0 a hn,Units.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact Units.ext (σ.commutes a)

variable (j : Lˣ →* D) (t : D →* D)
  (hfin : j.range.index ≠ 0)
  (heq : ∀ x, j ((onUnits σ) x) = t (j x)) (ht : ∀ z, t (t (t z)) = z)
  (hexact : (cyclicNorm t).ker = (cyclicDiff t).range)
  (hu : unitIndex j.ker (cyclicNorm (onUnits σ)) (cyclicDiff (onUnits σ)) ≠ 0)
  (hr : unitIndex j.ker (cyclicDiff (onUnits σ)) (cyclicNorm (onUnits σ)) =
    3 * unitIndex j.ker (cyclicNorm (onUnits σ)) (cyclicDiff (onUnits σ)))

def baseNormIndex (K : Type) [Field K] [Algebra K L] : ℕ :=
  ((j.comp (Units.map (algebraMap K L).toMonoidHom)).range ⊔
    (cyclicNorm t).range).relIndex (cyclicDiff t).ker

include hL hσ in
theorem quotient_base :
    quotientIndex j (cyclicDiff s) (cyclicNorm t) (cyclicDiff t) = baseNormIndex j t K := by
  rw [quotientIndex,onUnits_fixed hL σ hσ,MonoidHom.map_range]
  rfl

include hL hσ hfin heq ht hexact hu hr in
theorem base_norm_index_eq :
    baseNormIndex j t K =
      3 * obstructionIndex j (cyclicNorm s) (cyclicDiff s) (cyclicNorm t) := by
  rw [←quotient_base hL σ hσ j t]
  exact index_eq_of_units j (cyclicNorm s) (cyclicDiff s) (cyclicNorm t) (cyclicDiff t) hfin (norm_commute j s t heq)
    (diff_commute j s t heq) (norm_fixed s (onUnits_three hL σ))
    (norm_fixed t ht) (onUnits_exact hL σ hσ) hexact hu hr

include hL hσ hfin heq ht hexact hu hr in
/-- For the actual cubic field and a map j into the divisor group with
residue data, the unit index formula and the upper bound on the ray class
quotient suffice. The conclusion uses the ordinary field norm. -/
theorem global_norm_of_index_le_three (hQ : baseNormIndex j t K ≤ 3)
    (a : Kˣ) (ha : j (Units.map (algebraMap K L).toMonoidHom a) ∈ (cyclicNorm t).range) :
    ∃ b : Lˣ, Algebra.norm K (b:L) = (a:K) := by
  rw [←quotient_base hL σ hσ j t] at hQ
  have h := norm_of_index_le_three j (cyclicNorm s) (cyclicDiff s) (cyclicNorm t) (cyclicDiff t) hfin (norm_commute j s t heq)
    (diff_commute j s t heq) (norm_fixed s (onUnits_three hL σ))
    (norm_fixed t ht) (onUnits_exact hL σ hσ) hexact hu hr hQ
  have hh : Units.map (algebraMap K L).toMonoidHom a ∈ (cyclicNorm s).range := by
    rw [←h,onUnits_fixed hL σ hσ]
    exact ⟨⟨a,rfl⟩,ha⟩
  obtain ⟨b,hb⟩ := hh
  refine ⟨b,(algebraMap K L).injective ?_⟩
  rw [←onUnits_norm hL σ hσ,hb]
  rfl

end Field
end SelmerRank.CubicNormIndex
