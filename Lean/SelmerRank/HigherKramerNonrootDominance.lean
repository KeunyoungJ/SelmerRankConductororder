import SelmerRank.HigherKramerRamifiedResidual
import SelmerRank.HigherKramerNoTorsion

/-! A tame primitive bad cubic with no rational root and
outside the twisted-good locus has strictly dominant constant term. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerConstantChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_nonroot_dominance (hC : LocalConductorInput K)
    (p : LocalIntegers v × LocalIntegers v) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hp : localPrimitive v p) (hd : (localEquation v p).Δ ≠ 0)
    (hc : localConductorExponent v hC (localEquation v p) ≠ 0)
    (hn : ∀ t : F, t^3+(p.1:F)*t+(p.2:F) ≠ 0)
    (hg : ¬ (p.1 ∈ localResidueIdeal v 2 ∧ p.2 ∈ localResidueIdeal v 3 ∧
      w (localEquation v p).Δ = residueThreshold 6)) :
    w (p.1:F)^3 < w (p.2:F)^2 := by
  have hF : localForm v p ≠ 0 := by
    intro he
    rw [localEquation_disc,localDiscriminant,he,mul_zero] at hd
    exact hd rfl
  have h₁ := kramer_nonroot_disc v hv (p.1:F) (p.2:F) hn
  have h₂ := kramer_nonroot_bound v (p.1:F) (p.2:F) hn
  have h₃ : w (p.2:F) < 1 := by
    apply lt_of_le_of_ne p.2.property
    intro he
    have h := localConductor_tame_primitive hC v p hv hp hF
    have h' : localForm v p ∉ localResidueIdeal v 1 := by
      rw [mem_localResidueIdeal,show w (localForm v p:F) = _ from h₁,he,one_pow]
      rw [residueThreshold,←WithZero.exp_zero,WithZero.exp_le_exp]
      norm_num
    rw [ite_eq_right h'] at h
    exact hc h
  have h₆ : w (localEquation v p).Δ = w (p.2:F)^2 := by
    rw [localEquation_disc,localDiscriminant]
    change w (-(16:F)*(localForm v p:F)) = _
    rw [map_mul,(tameInvariant_unit v hv).2.2,one_mul]
    exact h₁
  apply lt_of_le_of_ne h₂
  intro he
  have hb : (p.2:F) ≠ 0 := fun e => hn 0 (by simp [e])
  have ha : (p.1:F) ≠ 0 := fun e => (pow_ne_zero _ ((w).ne_zero_iff.mpr hb)) (by rw [←he,e,map_zero,zero_pow (by decide)])
  have h₄ : ¬ (w (p.1:F) ≤ residueThreshold 4 ∧ w (p.2:F) ≤ residueThreshold 6) :=
    fun e => hp.elim (fun z => z ((mem_localResidueIdeal v _ _).mpr e.1))
      (fun z => z ((mem_localResidueIdeal v _ _).mpr e.2))
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr ha),←WithZero.exp_log ((w).ne_zero_iff.mpr hb),
    ←WithZero.exp_nsmul,←WithZero.exp_nsmul,WithZero.exp_injective.eq_iff,nsmul_eq_mul,nsmul_eq_mul] at he
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr hb),←WithZero.exp_zero,WithZero.exp_lt_exp] at h₃
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr ha),←WithZero.exp_log ((w).ne_zero_iff.mpr hb),
    residueThreshold,residueThreshold,WithZero.exp_le_exp,WithZero.exp_le_exp] at h₄
  apply hg
  rw [mem_localResidueIdeal,mem_localResidueIdeal,h₆,
    ←WithZero.exp_log ((w).ne_zero_iff.mpr ha),←WithZero.exp_log ((w).ne_zero_iff.mpr hb),
    residueThreshold,residueThreshold,residueThreshold,WithZero.exp_le_exp,WithZero.exp_le_exp,
    ←WithZero.exp_nsmul,WithZero.exp_injective.eq_iff,nsmul_eq_mul]
  omega

end SelmerRank.HigherRecord

