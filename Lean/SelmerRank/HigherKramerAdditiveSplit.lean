import SelmerRank.HigherKramerRootDistance
import SelmerRank.QuarticSmoothAffineChart
import SelmerRank.TameResidueField

/-! For additive reduction with three local roots the unramified
quadratic norm quotient has dimension two. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerSplitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_split_order (p : A × A) (x y z : F)
    (hx : x^3+(p.1:F)*x+(p.2:F) = 0) (hy : y^3+(p.1:F)*y+(p.2:F) = 0)
    (hz : z^3+(p.1:F)*z+(p.2:F) = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (completionOrder v (localEquation v p).Δ : ZMod 2) = 0 := by
  have hm (u t : F) (hu : u^3+(p.1:F)*u+(p.2:F) = 0)
      (ht : t^3+(p.1:F)*t+(p.2:F) = 0) (he : u ≠ t) : u^2+u*t+t^2+(p.1:F) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    rw [mul_zero]
    linear_combination hu - ht
  have hs : x+y+z = 0 := (mul_eq_zero.mp (show (y-z)*(x+y+z) = 0 by
    linear_combination hm x y hx hy hxy - hm x z hx hz hxz)).resolve_left (sub_ne_zero.mpr hyz)
  have ha : (p.1:F) = -(x^2+x*y+y^2) := by linear_combination hm x y hx hy hxy
  have hb : (p.2:F) = x*y*(x+y) := by rw [ha] at hx; linear_combination hx
  have hD : (localEquation v p).Δ = (4*(x-y)*(x-z)*(y-z))^2 := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [ha,hb,show z = -(x+y) by linear_combination hs]
    ring
  rw [hD,completionOrder,map_pow,WithZero.log_pow,nsmul_eq_mul,Int.cast_neg,Int.cast_mul,
    Int.cast_natCast,Nat.cast_ofNat,show (2:ZMod 2) = 0 by decide,zero_mul,neg_zero]

theorem kramer_split_additive (hC : LocalConductorInput K)
    (p : A × A) (d : Kˣ) (he : ordPrime K v d = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hd : (localEquation v p).Δ ≠ 0) (hp : localPrimitive v p)
    (hc : localConductorExponent v hC (localEquation v p) ≠ 0) (ha : w (p.1:F) < 1)
    (x y z : F) (hx : x^3+(p.1:F)*x+(p.2:F) = 0) (hy : y^3+(p.1:F)*y+(p.2:F) = 0)
    (hz : z^3+(p.1:F)*z+(p.2:F) = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (quadraticNormDimension (finiteUnitsMap v d) h (localEquation v p) : ZMod 2) =
      (localConductorExponent v hC (localEquation v p) : ZMod 2) +
        (completionOrder v (localEquation v p).Δ : ZMod 2) := by
  have hF : localForm v p ≠ 0 := by
    intro hu
    rw [localEquation_disc,localDiscriminant,hu,mul_zero] at hd
    exact hd rfl
  have hf : localForm v p ∈ localResidueIdeal v 1 := by
    by_contra hu
    rw [localConductor_tame_primitive hC v p hv hp hF,ite_eq_right hu] at hc
    exact hc rfl
  have hA : p.1 ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one]
    exact (Valuation.mem_maximalIdeal_iff (v:=w)).mpr ha
  have hB : w (p.2:F) < 1 := by
    have hu : (localForm v p) - 4*p.1^3 ∈ localResidueIdeal v 1 :=
      (localResidueIdeal v 1).sub_mem hf ((localResidueIdeal v 1).mul_mem_left _
        ((localResidueIdeal v 1).pow_mem_of_mem hA 3 (by decide)))
    rw [localForm,add_sub_cancel_left,localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,
      map_mul,map_pow,map_ofNat] at hu
    have h₃ := tameResidue_three_ne_zero v hv
    have h₂₇ : (27:LocalResidue v) ≠ 0 := by
      rw [show (27:LocalResidue v) = 3^3 by ring]
      exact pow_ne_zero _ h₃
    have h₂ := sq_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left h₂₇)
    exact lt_of_le_of_ne p.2.property (fun he => (localResidue_nonzero_iff_valuation_one v _).mpr he h₂)
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  have hD := kramer_root_distance v p hv hp ha hB x y z hx hy hz hxy hxz hyz
  have he' : quadraticNormDimension (finiteUnitsMap v d) h W = 2 := by
    rcases hD with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact kramer_three_roots v d he h hv W hd x y z hx hy hz hxy hxz hyz
        (by rw [h₁]; decide) (by rw [h₂]; decide)
    · exact kramer_three_roots v d he h hv W hd x z y hx hz hy hxz hxy hyz.symm
        (by rw [h₁]; decide) (by rw [h₂]; decide)
    · exact kramer_three_roots v d he h hv W hd y z x hy hz hx hyz hxy.symm hxz.symm
        (by rw [h₁]; decide) (by rw [h₂]; decide)
  change quadraticNormDimension (finiteUnitsMap v d) h (localEquation v p) = 2 at he'
  rw [he',localConductor_tame_primitive hC v p hv hp hF,ite_eq_left hf,ite_eq_left hA,
    kramer_split_order v p x y z hx hy hz hxy hxz hyz,add_zero]

end SelmerRank.HigherRecord

