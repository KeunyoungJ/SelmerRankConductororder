import SelmerRank.HigherKramerAntiSigns
import SelmerRank.HigherKramerRationalPair

/-! The split cubic is determined by a choice of isolated root
and a scaling factor of valuation zero or one. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def TameRationalSplitSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (x y z b : LocalField v),
    TameRamifiedDatum hC v p a x →
    shortRhs (localEquation v p) y = 0 → shortRhs (localEquation v p) z = 0 → y ≠ z →
    localValuation v (x-y) = localValuation v b →
    localValuation v (x-z) = localValuation v b →
    localValuation v (y-z) < localValuation v b → (b = 1 ∨ b = (finiteUnitsMap v a).val) →
    (if ∃ t : LocalField v, t^2 = -(3*(x/b)/2) then (1:ZMod 2) else 0) =
      R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) +
        normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p)

theorem kramer_rational_split_sign (hL : TameRationalSplitSign R) :
    TameRationalSplitResidual R := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro r h hd _ _ hn
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd.1)
  have hv := kramer_tame_six v hd.2.2.2.1
  have hp := hd.2.1
  have hf : localForm v p ≠ 0 := by
    intro e
    apply hd.1
    rw [localEquation_disc,localDiscriminant,e,mul_zero]
    rfl
  have hF : localForm v p ∈ localResidueIdeal v 1 := by
    by_contra hz
    have he := hd.2.2.2.2.1
    rw [localConductor_tame_primitive hC v p hv hp hf,ite_eq_right hz] at he
    exact he rfl
  have hl : localValuation v (localEquation v p).Δ < 1 := by
    rw [localEquation_disc,localDiscriminant,←ValuationSubring.coe_subtype,map_mul,map_neg,map_ofNat,map_mul]
    have h₄ := (localTame_constants v hv).2.1
    have hz : localValuation v (16:F) = 1 := by
      rw [show (16:F) = 4^2 by ring,map_pow,h₄,one_pow]
    rw [(localValuation v).map_neg,hz,one_mul]
    rw [localResidueIdeal_one] at hF
    exact (Valuation.mem_maximalIdeal_iff (v:=localValuation v)).mp hF
  have hr : r^3+(p.1:F)*r+(p.2:F) = 0 := hd.2.2.2.2.2.1
  obtain ⟨u,hu'⟩ := hn
  let s := (-r+u)/2
  let t := (-r-u)/2
  have hs : s^3+(p.1:F)*s+(p.2:F) = 0 := by
    unfold s
    linear_combination hr + (u-3*r)/8*hu'
  have ht : t^3+(p.1:F)*t+(p.2:F) = 0 := by
    unfold t
    linear_combination hr + (-u-3*r)/8*hu'
  have hΔ : (localEquation v p).Δ = (4*(3*r^2+(p.1:F))*u)^2 := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    linear_combination -16*(3*r^2+(p.1:F))^2*hu'
  have hu₀ : u ≠ 0 := fun hz => hd.1 (by rw [hΔ,hz,mul_zero,zero_pow (by decide)])
  have hxy : s ≠ t := by
    intro hh
    apply hu₀
    unfold s t at hh
    linear_combination hh
  have hc : 3*r^2+(p.1:F) ≠ 0 := fun hz => hd.1 (by rw [hΔ,hz,mul_zero,zero_mul,zero_pow (by decide)])
  have hxr : s ≠ r := by
    intro hh
    apply hc
    unfold s at hh
    linear_combination hu'/4 - (u+3*r)/2*hh
  have hyr : t ≠ r := by
    intro hh
    apply hc
    unfold t at hh
    linear_combination hu'/4 + (u-3*r)/2*hh
  obtain ⟨x,y,z,b,hx,hy,hz,hne,h₁,h₂,h₃,hb⟩ := kramer_rational_pair v hv a hd.2.2.1 p hp hl
    hd.2.2.2.2.2.2 r s t hr hs ht hxr.symm hyr.symm hxy
  have hD : TameRamifiedDatum hC v p a x :=
    ⟨hd.1,hp,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,hx,hd.2.2.2.2.2.2⟩
  rw [kramer_scaled_pair v hv a hd.2.2.1 h (localEquation v p) x y z b hx hy hz hne h₁ h₂ h₃ hb,
    ←hL v p a x y z b hD hy hz hne h₁ h₂ h₃ hb]
  split <;> decide

end SelmerRank.HigherRecord

