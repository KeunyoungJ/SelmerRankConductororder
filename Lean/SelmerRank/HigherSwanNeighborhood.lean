import SelmerRank.HigherSwanStable
import SelmerRank.HigherSwanMotion

/-! Passage from the spectral norm to the residue neighborhoods used for
short integral equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Filter NumberField WeierstrassCurve
open scoped Classical NumberField Topology
namespace SelmerRank.HigherRecord
attribute [local instance] inertiaNormedField inertiaNormedAlgebra inertiaUltra
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "E" => AlgebraicClosure F
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem local_residue_small (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ∀ x : LocalIntegers v, x ∈ localResidueIdeal v n → ‖(x:F)‖ < r := by
  let z := algebraMap K F (globalUniformizer v : K)
  have hz : w z = residueThreshold 1 := by
    simpa [z,residueThreshold] using localValuation_uniformizer v 1
  have h₁ : ‖z‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    change w z < 1
    rw [hz,residueThreshold,←WithZero.exp_zero,WithZero.exp_lt_exp]
    norm_num
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr h₁
  refine ⟨n,fun x hx => ?_⟩
  have h : ‖(x:F)‖ ≤ ‖z^n‖ := by
    apply (div_le_one (norm_pos_iff.mpr (pow_ne_zero n (show z ≠ 0 from
      _root_.map_ne_zero _ |>.mpr (Units.ne_zero _))))).mp
    rw [←norm_div,Valued.toNormedField.norm_le_one_iff]
    change w ((x:F)/z^n) ≤ 1
    have hz' : 0 < w z := hz ▸ WithZero.exp_pos
    rw [map_div₀,map_pow,div_le_iff₀ (pow_pos hz' n),
      one_mul,hz,residueThreshold,←WithZero.exp_nsmul,nsmul_eq_mul]
    have h' : w (x:F) ≤ residueThreshold n := hx
    rw [residueThreshold] at h'
    simpa using h'
  rw [norm_pow] at h
  exact h.trans_lt hn

theorem local_torsion_stability_direct (K : Type) [Field K] [NumberField K] :
    LocalTorsionStability K := by
  intro v a h
  let W := localEquation v a
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  have hW := localEquation_nonsingular v a h
  have ht := local_torsion_nhds v W hW
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ht
  have hne : (localForm v a:(LocalField v)) ≠ 0 := fun he => h (Subtype.ext he)
  have hp : 0 < min r ‖(localForm v a:(LocalField v))‖ := lt_min hr (norm_pos_iff.mpr hne)
  obtain ⟨n,hn⟩ := local_residue_small v _ hp
  refine ⟨n,fun b hb => ?_⟩
  let V := localEquation v b
  have hb' : localForm v b ≠ 0 := by
    intro he
    have hh := (lt_min_iff.mp (hn _ (localForm_congruent hb))).2
    rw [he,sub_zero] at hh
    exact hh.false
  have hd : ((V⁄(AlgebraicClosure (LocalField v))).a₄,(V⁄(AlgebraicClosure (LocalField v))).a₆) ∈ Metric.ball ((W⁄(AlgebraicClosure (LocalField v))).a₄,(W⁄(AlgebraicClosure (LocalField v))).a₆) r := by
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
    change ‖algebraMap (LocalField v) (AlgebraicClosure (LocalField v)) a.1 - algebraMap (LocalField v) (AlgebraicClosure (LocalField v)) b.1‖ < r ∧
      ‖algebraMap (LocalField v) (AlgebraicClosure (LocalField v)) a.2 - algebraMap (LocalField v) (AlgebraicClosure (LocalField v)) b.2‖ < r
    rw [←map_sub,←map_sub,norm_algebraMap,norm_algebraMap,norm_one,mul_one,mul_one]
    exact ⟨(lt_min_iff.mp (hn _ hb.1)).1,(lt_min_iff.mp (hn _ hb.2)).1⟩
  exact hr' hd V ⟨rfl,rfl,rfl⟩ (localEquation_nonsingular v b hb') rfl

theorem local_conductor_stability_direct (h : LocalConductorInput K) : LocalConductorStability h :=
  local_conductor_stability h (local_torsion_stability_direct K)

end SelmerRank.HigherRecord

