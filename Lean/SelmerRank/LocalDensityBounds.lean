import SelmerRank.LocalHaar

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NumberField Classical Topology ENNReal Function

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def localForm (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) : LocalIntegers v :=
  4*p.1^3+27*p.2^2

def localPrimitive (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) : Prop :=
  p.1 ∉ localResidueIdeal v 4 ∨ p.2 ∉ localResidueIdeal v 6

theorem localForm_continuous (v : FinitePrime K) :
    Continuous (localForm v) := by
  unfold localForm
  fun_prop

theorem localResidueIdeal_open (v : FinitePrime K) (n : ℕ) :
    IsOpen (localResidueIdeal v n : Set (LocalIntegers v)) := by
  have he : (localResidueIdeal v n : Set (LocalIntegers v)) =
      Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {0} := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  rw [he]
  exact localResidue_fiber_open v n 0

theorem localResidueIdeal_closed (v : FinitePrime K) (n : ℕ) :
    IsClosed (localResidueIdeal v n : Set (LocalIntegers v)) :=
  AddSubgroup.isClosed_of_isOpen (localResidueIdeal v n).toAddSubgroup
    (localResidueIdeal_open v n)

theorem localPrimitive_measurable (v : FinitePrime K) :
    MeasurableSet {p | localPrimitive v p} := by
  unfold localPrimitive
  exact ((localResidueIdeal_closed v 4).measurableSet.compl.preimage measurable_fst).union
    ((localResidueIdeal_closed v 6).measurableSet.compl.preimage measurable_snd)

theorem localPrimitive_mass (v : FinitePrime K) :
    (localPairHaar v).real {p | localPrimitive v p} = 1 - 1 / primeNorm v^10 := by
  have he : {p | localPrimitive v p} =
      ((localResidueIdeal v 4 : Set (LocalIntegers v)) ×ˢ
        (localResidueIdeal v 6 : Set (LocalIntegers v)))ᶜ := by
    ext p
    change (_ ∨ _) ↔ ¬ (_ ∧ _)
    exact not_and_or.symm
  rw [he,measureReal_compl ((localResidueIdeal_open v 4).measurableSet.prod
    (localResidueIdeal_open v 6).measurableSet),probReal_univ,localPairHaar,
    Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul,← Measure.real_def,← Measure.real_def,
    localResidueIdeal_mass,localResidueIdeal_mass,← mul_div_mul_comm,one_mul,← pow_add]

theorem localForm_zero_null (v : FinitePrime K) :
    localPairHaar v {p | localForm v p = 0} = 0 := by
  have hm : MeasurableSet {p | localForm v p = 0} :=
    (isClosed_singleton.preimage (localForm_continuous v)).measurableSet
  rw [localPairHaar,Measure.prod_apply hm]
  suffices h : ∀ a : LocalIntegers v, localHaar v (Prod.mk a ⁻¹' {p | localForm v p = 0}) = 0 by
    simp_rw [h,lintegral_zero]
  intro a
  let S := Prod.mk a ⁻¹' {p | localForm v p = 0}
  change localHaar v S = 0
  by_cases hs : S.Nonempty
  · obtain ⟨b,hb⟩ := hs
    have hsub : S ⊆ {b,-b} := by
      intro y hy
      change 4*a^3+27*y^2 = 0 at hy
      change 4*a^3+27*b^2 = 0 at hb
      have he : y^2 = b^2 := mul_left_cancel₀ (by
        intro h
        have he := congrArg (fun x : LocalIntegers v => (x:LocalField v)) h
        change (27 : LocalField v) = 0 at he
        exact (show (27:K) ≠ 0 by norm_num) ((algebraMap K (LocalField v)).injective (by simpa only [map_ofNat,map_zero] using he)))
        (add_left_cancel (hy.trans hb.symm))
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp he
    exact measure_mono_null hsub (((Set.finite_singleton (-b)).insert b).measure_zero _)
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

theorem localResidueBall_mass (v : FinitePrime K) (n : ℕ) (x : LocalIntegers v) :
    (localHaar v).real {y | localValuation v ((y:LocalField v)-x) ≤ residueThreshold n} =
      1 / primeNorm v^n := by
  have he : {y : LocalIntegers v | localValuation v ((y:LocalField v)-x) ≤ residueThreshold n} =
      Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹'
        {Ideal.Quotient.mk (localResidueIdeal v n) x} := by
    ext y
    exact (Ideal.Quotient.eq (I := localResidueIdeal v n)).symm
  rw [he,localResidue_fiber_mass]

/-- Two root balls for any quadratic congruence whose coefficient valuation
and one solution's doubling valuation are controlled. No lifting theorem
is needed for this upper bound. -/
theorem quadraticCongruence_two_balls (v : FinitePrime K)
    (a c b₀ : LocalIntegers v) (m t h : ℕ)
    (hc : localValuation v (c:LocalField v) = residueThreshold t)
    (hb : residueThreshold h ≤ localValuation v (2*(b₀:LocalField v)))
    (h₀ : localValuation v ((a:LocalField v)+c*(b₀:LocalField v)^2) ≤ residueThreshold m)
    (b : LocalIntegers v)
    (h₁ : localValuation v ((a:LocalField v)+c*(b:LocalField v)^2) ≤ residueThreshold m) :
    localValuation v ((b:LocalField v)-b₀) ≤ residueThreshold (m-(t+h)) ∨
      localValuation v ((b:LocalField v)+b₀) ≤ residueThreshold (m-(t+h)) := by
  let val := localValuation v
  by_cases hm : t+h ≤ m
  · have hprod : val (c:LocalField v) * val ((b:LocalField v)-b₀) * val ((b:LocalField v)+b₀) ≤
        residueThreshold m := by
      rw [← map_mul,← map_mul]
      rw [show (c:LocalField v)*((b:LocalField v)-b₀)*((b:LocalField v)+b₀) =
        ((a:LocalField v)+c*(b:LocalField v)^2)-((a:LocalField v)+c*(b₀:LocalField v)^2) by ring]
      exact (val.map_sub _ _).trans (max_le h₁ h₀)
    have hmax : residueThreshold h ≤ max (val ((b:LocalField v)-b₀)) (val ((b:LocalField v)+b₀)) := by
      have hh := val.map_sub ((b:LocalField v)+b₀) ((b:LocalField v)-b₀)
      rw [show ((b:LocalField v)+b₀)-((b:LocalField v)-b₀) = 2*(b₀:LocalField v) by ring,max_comm] at hh
      exact hb.trans hh
    have he : residueThreshold t * residueThreshold h * residueThreshold (m-(t+h)) = residueThreshold m := by
      rw [residueThreshold,residueThreshold,residueThreshold,residueThreshold,← WithZero.exp_add,← WithZero.exp_add]
      congr 1
      omega
    rw [show val (c:LocalField v) = residueThreshold t from hc] at hprod
    rcases le_max_iff.mp hmax with hleft|hright
    · right
      by_contra! hh
      have hl : 0 < residueThreshold t * residueThreshold h := by
        rw [residueThreshold,residueThreshold,← WithZero.exp_add]
        exact zero_lt_iff.mpr WithZero.exp_ne_zero
      have hbad := mul_lt_mul_of_pos_left hh hl
      rw [he] at hbad
      exact hbad.not_ge ((mul_le_mul (mul_le_mul le_rfl hleft zero_le zero_le) le_rfl zero_le zero_le).trans hprod)
    · left
      by_contra! hh
      have hl : 0 < residueThreshold t * residueThreshold h := by
        rw [residueThreshold,residueThreshold,← WithZero.exp_add]
        exact zero_lt_iff.mpr WithZero.exp_ne_zero
      have hbad := mul_lt_mul_of_pos_left hh hl
      rw [he] at hbad
      have hp : residueThreshold t * residueThreshold h * val ((b:LocalField v)-b₀) ≤ residueThreshold m := by
        rw [mul_assoc,mul_comm (residueThreshold h),← mul_assoc]
        exact (mul_le_mul le_rfl hright zero_le zero_le).trans hprod
      exact hbad.not_ge hp
  · left
    have he : m-(t+h) = 0 := by omega
    rw [he,residueThreshold]
    change val ((b:LocalField v)-b₀) ≤ WithZero.exp 0
    rw [WithZero.exp_zero]
    exact (val.map_sub _ _).trans (max_le b.property b₀.property)

end SelmerRank
