import SelmerRank.HigherSwanCompare
import SelmerRank.LocalDensityStability

/-! On the short integral equations, local constancy of the auxiliary
torsion data suffices for stability of the conductor exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def LocalTorsionStability (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v), localForm v p ≠ 0 →
    ∃ n : ℕ, ∀ q, localPairCongruent v n p q →
      LocalTorsionMatch v (localEquation v p) (localEquation v q)

theorem local_conductor_stability (hC : LocalConductorInput K) (h : LocalTorsionStability K) :
    LocalConductorStability hC := by
  intro v p hp
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  let W := localEquation v p
  let w := localValuation v
  have hW := localEquation_nonsingular v p hp
  have h₁₂ : w 12 ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (12:LocalIntegers v)
  have hg : 0 < w W.Δ * w 12 :=
    mul_pos (w.pos_iff.mpr hW) (w.pos_iff.mpr (by norm_num))
  let m := (-(w W.Δ * w 12).log).toNat + 1
  have h₀ : residueThreshold m < w W.Δ * w 12 := by
    rw [residueThreshold,← WithZero.exp_log hg.ne',WithZero.exp_lt_exp]
    dsimp [m]
    omega
  have h₁ := h₀.trans_le (mul_le_of_le_one_right zero_le h₁₂)
  obtain ⟨n,hn⟩ := h v p hp
  refine ⟨max m n,fun q hq => ?_⟩
  let V := localEquation v q
  have hq' := localPairCongruent_symm (localPairCongruent_mono (le_max_left m n) hq)
  have hd : w (V.Δ-W.Δ) < w W.Δ := by
    dsimp [V,W]
    rw [localEquation_disc,localEquation_disc]
    rw [show W = localEquation v p from rfl,localEquation_disc] at h₁
    exact ((mem_localResidueIdeal v m _).mp (localDiscriminant_congruent hq')).trans_lt h₁
  have he : w V.Δ = w W.Δ := by
    rw [show V.Δ = W.Δ + (V.Δ-W.Δ) by ring,w.map_add_eq_of_lt_left hd]
  have hV : V.Δ ≠ 0 := w.ne_zero_iff.mp (he.trans_ne (w.ne_zero_iff.mpr hW))
  have hp' : localForm v q ≠ 0 := by
    intro hq₀
    apply hV
    rw [show V = localEquation v q from rfl,localEquation_disc,localDiscriminant,hq₀]
    simp
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : V.IsShortNF := ⟨rfl,rfl,rfl⟩
  refine ⟨hp',local_short_conductor_compare v W V hC
    (hn q (localPairCongruent_mono (le_max_right m n) hq))
    (localEquation_integral v p) (localEquation_integral v q) hW hV he.symm ?_ ?_⟩
  · exact ((mem_localResidueIdeal v m _).mp hq'.1).trans_lt h₀
  · exact ((mem_localResidueIdeal v m _).mp hq'.2).trans_lt h₁

end SelmerRank.HigherRecord

