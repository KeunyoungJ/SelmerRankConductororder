import SelmerRank.HigherKramerLocal
import SelmerRank.HigherRootBit
import SelmerRank.HigherHilbertIndex

/-! Extend the unramified twist sign from global pairs to all
nonsingular short equations over the completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (hR : LocalBadSignStability R)

include hR in
theorem kramer_root_unramified (d : Kˣ) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (he : (2:ℤ) ∣ ordPrime K v d) (x y : F) (hd : (localShort x y).Δ ≠ 0) :
    R.bit v (localShortTwist x y (finiteUnitsMap v d)) + R.bit v (localShort x y) =
      (localConductorExponent v hC (localShort x y) : ZMod 2) *
        finiteHilbertBit v d (globalUniformizer v) := by
  let e := finiteUnitsMap v d
  have hT : (localShortTwist x y e).Δ ≠ 0 := by
    have ht : (localShortTwist x y e).Δ = e.val^6 * (localShort x y).Δ := by
      simp [localShortTwist,localShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
        WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
      ring
    rw [ht]
    exact mul_ne_zero (pow_ne_zero _ e.ne_zero) hd
  have hs := local_root_stability_direct R hR
  obtain ⟨n,hn⟩ := hs v _ hd
  obtain ⟨m,hm⟩ := hs v _ hT
  have ha (z : F) (r : ℕ) : ∃ u : K, w (algebraMap K F u-z) ≤ residueThreshold n ∧
      w (e.val^r * algebraMap K F u-e.val^r*z) ≤ residueThreshold m := by
    have ho := (localValuation_ball_open v n z).inter
      ((localValuation_ball_open v m (e.val^r*z)).preimage ((continuous_const (y:=e.val^r)).mul continuous_id))
    exact (v.denseRange_algebraMap K).exists_mem_open ho
      ⟨z,by simp⟩
  obtain ⟨a,h₁,h₂⟩ := ha x 2
  obtain ⟨b,h₃,h₄⟩ := ha y 3
  have h₀ := hn (localShort (algebraMap K F a) (algebraMap K F b))
    (by simp [localShort]) (by simp [localShort]) (by simp [localShort]) h₁ h₃
  have h₅ := hm (localShortTwist (algebraMap K F a) (algebraMap K F b) e)
    (by simp [localShortTwist,localShort]) (by simp [localShortTwist,localShort])
    (by simp [localShortTwist,localShort]) h₂ h₄
  let p : Pair K := ⟨(a,b),by
    intro hz
    apply h₀.1
    have h := congrArg (algebraMap K F) hz
    simp only [map_add,map_pow,map_mul,map_ofNat,map_zero] at h
    simp [localShort,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    linear_combination -16*h⟩
  have ht := (R.unramified_twist v p d (fun h => ((hilbert_tame_ramified v hv d).mp h) he)).2
  rw [h₀.2.1,h₀.2.2,h₅.2.2]
  simpa [p,shortCurve,twistPair,WeierstrassCurve.baseChange,WeierstrassCurve.map,localShort,localShortTwist,e,finiteUnitsMap] using ht

end SelmerRank.HigherRecord

