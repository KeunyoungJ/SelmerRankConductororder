import SelmerRank.HigherHaarMain
import SelmerRank.HigherRealBox

/-! Choose the cutoff and the core radius simultaneously, allowing
the full box volume in the first omitted band. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice
variable {K : Type} [Field K] [NumberField K]

theorem error_parameters (d e n c : ℕ) (hd : 0 < d) (he : 0 < e) (hn : 0 < n) :
    ∃ δ b ε t : ℝ,
      0 < δ ∧ δ*(2*c*d+3:ℕ) < κ e n/2 ∧
      0 < b ∧ b ≤ 1 ∧ 2*b = δ ∧
      0 < ε ∧ ε ≤ 1/10 ∧ 5*d*ε ≤ 1/(2*(n:ℝ)) ∧ 5*d*ε ≤ b/16 ∧
      0 < t ∧ t < 5/6 ∧ 5/6-κ e n/2+δ ≤ t ∧ 5/6-b/(16*e) ≤ t := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk : 0 < κ e n := by unfold κ; positivity
  let A := ((2*c*d+3:ℕ):ℝ)
  have hA : 0 < A := by unfold A; positivity
  let δ := min 1 (κ e n/(4*A))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hδ'' : δ*A < κ e n/2 := by
    have h : δ*(4*A) ≤ κ e n := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  let b := δ/2
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := by unfold b; linarith
  let ε := min (1/10) ((min (1/(2*(n:ℝ))) (b/16))/(5*d))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : 5*d*ε ≤ min (1/(2*(n:ℝ))) (b/16) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ha : 1 ≤ A := by unfold A; exact_mod_cast (by omega : 1 ≤ 2*c*d+3)
  have ht : δ < κ e n/2 := lt_of_le_of_lt (le_mul_of_one_le_right hδ.le ha) hδ''
  have hb'' : 0 < b/(16*e) := by positivity
  have hb''' : b/(16*e) ≤ 1/16 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  refine ⟨δ,b,ε,max (5/6-κ e n/2+δ) (5/6-b/(16*e)),hδ,hδ'',hb,hb',by unfold b; ring,
    hε,min_le_left _ _,hε'.trans (min_le_left _ _),hε'.trans (min_le_right _ _),
    (by linarith [le_max_right (5/6-κ e n/2+δ) (5/6-b/(16*e))]),max_lt (by linarith)
      (by linarith),le_max_left _ _,le_max_right _ _⟩

theorem volume_box {d : ℕ} (B : Set (Index d K → ℝ)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ x ∈ B, ∀ i, |x i| ≤ R) :
    volume B ≠ ⊤ ∧ volume.real B ≤ (2*R)^(d*Module.finrank ℚ K) := by
  let T : Set (Index d K → ℝ) := Set.pi univ (fun _ => Icc (-R) R)
  have ht : volume T < ⊤ := (isCompact_univ_pi (fun _ => isCompact_Icc)).measure_lt_top
  have hs : B ⊆ T := fun x hx i _ => abs_le.mp (hb x hx i)
  refine ⟨ne_top_of_le_ne_top ht.ne (measure_mono hs), (measureReal_mono hs ht.ne).trans_eq ?_⟩
  unfold T
  rw [Measure.real_def,volume_pi,Measure.pi_pi]
  simp [Real.volume_Icc,ENNReal.toReal_ofReal (show 0 ≤ R+R by linarith),Index,two_mul]


theorem volume_cost {d e : ℕ} (he : 0 < e) (hde : 6*d = 5*e)
    (B : Set (Index d K → ℝ)) (R Z ε b E : ℝ) (hR : 1 ≤ R) (hz : 1 ≤ Z)
    (hε : 5*d*ε ≤ b/16) (hE : 0 ≤ E)
    (hb : ∀ x ∈ B, ∀ i, |x i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) :
    volume B ≠ ⊤ ∧ volume.real B / ZLattice.covolume (mixedEmbedding.integerLattice K)^d *
      (E/(Z^b)^(1/(8*e):ℝ)) ≤
      ((2*R)^(d*Module.finrank ℚ K) / ZLattice.covolume (mixedEmbedding.integerLattice K)^d * E) *
        Z^(5/6-b/(16*e)) := by
  have hZ := zero_lt_one.trans_le hz
  have hR' := zero_lt_one.trans_le hR
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hd' : 6*(d:ℝ) = 5*e := by exact_mod_cast hde
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin,hvol⟩ := volume_box B _ (by positivity) hb
  refine ⟨hfin,?_⟩
  have hc := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hvol
    (pow_nonneg hc.le _)) (by positivity)).trans ?_
  rw [←mul_assoc,mul_pow,←Real.rpow_mul_natCast hZ.le,←Real.rpow_mul hZ.le]
  have hx : boxExponent e (Module.finrank ℚ K) ε * (d*Module.finrank ℚ K:ℕ) -
      b*(1/(8*e)) ≤ 5/6-b/(16*e) := by
    rw [boxExponent,Nat.cast_mul]
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz hx) (by positivity))
  rw [Real.rpow_sub hZ]
  apply le_of_eq
  ring

end SelmerRank.HigherRecord
