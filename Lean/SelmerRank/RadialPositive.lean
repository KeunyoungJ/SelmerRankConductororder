import SelmerRank.CellProductMass

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem radialRecord_mass (j : ℕ) : conductorCoordinateLaw (radialRecord j) =
    ENNReal.ofReal ((1/((j:ℝ)+1))^(5/6:ℝ)-(1/((j:ℝ)+2))^(5/6:ℝ)) := by
  let a := 1/((j:ℝ)+2)
  let b := 1/((j:ℝ)+1)
  have h0 : 0 < a := by positivity
  have h1 : a < b := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    linarith
  have hb : b ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by positivity)
  have he : radialRecord j = Iio b \ Iio a := by
    ext x
    simp [radialRecord,a,b,and_comm]
  rw [he,measure_sdiff (Iio_subset_Iio h1.le) measurableSet_Iio.nullMeasurableSet (measure_ne_top _ _),
    conductorCoordinate_interval_mass h0.le (h1.le.trans hb),conductorCoordinate_interval_mass (h0.le.trans h1.le) hb]
  -- The order of the masses is fixed by the strict inequality a < b.
  rw [← ENNReal.ofReal_sub _ (Real.rpow_nonneg h0.le _)]

theorem radialRecord_mass_pos (j : ℕ) : 0 < conductorCoordinateLaw (radialRecord j) := by
  rw [radialRecord_mass]
  apply ENNReal.ofReal_pos.mpr
  apply sub_pos.mpr
  apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  linarith

theorem radialRecord_all_admissible (H : HilbertInput K) (Γ : FiniteTwistGroup K) (b : RamifiedTestRecord H Γ) :
    ∃ j : ℕ, radialRecordEvent H Γ b j (fun _ => true) = radialRecord j := by
  let := Γ.property
  let := Fintype.ofFinite Γ.val
  let C := ∑ d : Γ.val, recordCost H Γ b d
  obtain ⟨j,hj⟩ := exists_nat_gt C
  refine ⟨j,?_⟩
  ext t
  constructor
  · exact fun h => h.1
  · intro ht
    refine ⟨ht,?_⟩
    intro d
    rw [decide_eq_true_eq]
    have hC : recordCost H Γ b d ≤ C := Finset.single_le_sum (fun e _ => (recordCost_pos H Γ b e).le) (Finset.mem_univ _)
    have hpos := recordCost_pos H Γ b d
    have ht' := (radialRecord_pos j t ht).1
    have hlt : t*recordCost H Γ b d < (1/((j:ℝ)+1))*recordCost H Γ b d :=
      mul_lt_mul_of_pos_right ht.2 hpos
    apply hlt.trans
    rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    exact hC.trans_lt (hj.trans (lt_add_one _))

end SelmerRank
