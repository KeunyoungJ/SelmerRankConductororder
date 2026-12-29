import SelmerRank.HigherKramerSimpleRoot
import SelmerRank.HigherKramerCenterPair

/-! For the multiplicative case it suffices to compute the norm
parity using a root with unit derivative and a close pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def TameSimpleResidual (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (6:𝓞 K) ∉ v.asIdeal → ordPrime K v a = 0 →
      ∀ (W : WeierstrassCurve (LocalField v)) [W.IsShortNF] [W.IsElliptic]
        (r : LocalField v), shortRhs W r = 0 →
      localValuation v (3*r^2+W.a₄) = 1 →
      localValuation v (-3*r^2-4*W.a₄) < 1 →
      (quadraticNormDimension (finiteUnitsMap v a) h W : ZMod 2) =
        1 + (completionOrder v (-3*r^2-4*W.a₄) : ZMod 2)

theorem kramer_simple_residual (hC : LocalConductorInput K) (H : TameSimpleResidual K) :
    TameMultiplicativeResidual hC := by
  intro v p a
  let F := LocalField v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv hc _ _ ha
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have hv' := kramer_tame_six v hv
  have hf : localForm v p ≠ 0 := by
    intro he'
    rw [localEquation_disc,localDiscriminant,he',mul_zero] at hd
    exact hd rfl
  have hF : localForm v p ∈ localResidueIdeal v 1 := by
    by_contra hz
    rw [localConductor_tame_primitive hC v p hv' hp hf,ite_eq_right hz] at hc
    exact hc rfl
  have hA : p.1 ∉ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one]
    exact fun hz => ((Valuation.mem_maximalIdeal_iff (v:=localValuation v)).mp hz).ne ha
  obtain ⟨r,hr,hc'⟩ := kramer_simple_root v hv' p ha hF
  let c := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  have h₃ : (localEquation v p).Δ = (4*c)^2*D := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold c D
    ring
  have hw : localValuation v (localEquation v p).Δ = localValuation v D := by
    rw [h₃,map_mul,map_pow,map_mul,(localTame_constants v hv').2.1,show localValuation v c = 1 from hc',
      one_mul,one_pow,one_mul]
  have hD : localValuation v D < 1 := by
    rw [←hw,localEquation_disc,localDiscriminant,←ValuationSubring.coe_subtype,map_mul,map_neg,map_ofNat,map_mul]
    have h₄ := (localTame_constants v hv').2.1
    have hz : localValuation v (16:F) = 1 := by
      rw [show (16:F) = 4^2 by ring,map_pow,h₄,one_pow]
    rw [(localValuation v).map_neg,hz,one_mul]
    rw [localResidueIdeal_one] at hF
    exact (Valuation.mem_maximalIdeal_iff (v:=localValuation v)).mp hF
  rw [localConductor_tame_primitive hC v p hv' hp hf,ite_eq_left hF,ite_eq_right hA,
    completionOrder,hw,Nat.cast_one]
  exact H v a h hv' he W r hr hc' hD

end SelmerRank.HigherRecord

