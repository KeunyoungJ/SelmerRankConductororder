import SelmerRank.CubicPointArrival
import SelmerRank.LocalPolynomialLift
import SelmerRank.TernaryCubicPrecision

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem cubic_monic_linear_lift (a b d : A) (hd : d ∈ localResidueIdeal v 1) :
    ∃ z : A, a*z^3+b*z^2+z+d = 0 := by
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ =>
    C a * X 0 ^ 3 + C b * X 0 ^ 2 + X 0
  have he (i : Fin 1) : -d - eval 0 (p i) ∈ localResidueIdeal v 1 := by
    simpa [p] using (localResidueIdeal v 1).neg_mem hd
  obtain ⟨y,_,hy⟩ := regularPolynomial_local_lift v p 0 (fun _ => -d) he (by
    rw [Matrix.det_fin_one]
    simp [p])
  refine ⟨y 0,eq_neg_iff_add_eq_zero.mp ?_⟩
  simpa [p] using hy 0

/-- Strong Hensel lifting, after scaling the variable by the linear
coefficient. Works at every finite place, including those over 2 and 3. -/
theorem cubic_strong_local_zero (a b c d : LocalField v)
    (ha : localValuation v a ≤ 1) (hb : localValuation v b ≤ 1)
    (hc : localValuation v c ≤ 1) (h : localValuation v d < localValuation v (c^2)) :
    ∃ z : LocalField v, a*z^3+b*z^2+c*z+d = 0 := by
  have h3 : c^2 ≠ 0 := (localValuation v).pos_iff.mp (lt_of_le_of_lt zero_le h)
  have hq : localValuation v (d/c^2) < 1 := by
    rw [map_div₀,div_lt_iff₀ ((localValuation v).pos_iff.mpr h3),one_mul]
    exact h
  let q : A := ⟨d/c^2,hq.le⟩
  have hq' : q ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_iff]
    by_cases h0 : q = 0
    · exact Or.inl h0
    right
    have hqlt : localValuation v (q:LocalField v) < 1 := hq
    rw [localNatOrder_val v q h0,residueThreshold,←WithZero.exp_zero,WithZero.exp_lt_exp] at hqlt
    omega
  have h₀ : c ≠ 0 := fun h' => h3 (by rw [h']; simp)
  obtain ⟨z,hz⟩ := cubic_monic_linear_lift v ((⟨a,ha⟩:A)*⟨c,hc⟩) ⟨b,hb⟩ q hq'
  have he := congrArg (LocalIntegers v).subtype hz
  simp only [map_add,map_mul,map_pow,map_zero] at he
  change a*c*(z:LocalField v)^3+b*(z:LocalField v)^2+(z:LocalField v)+d/c^2 = 0 at he
  field_simp [h₀] at he
  exact ⟨c*z,by linear_combination he⟩

theorem cubic_strong_zero_of_precision (a b c d : LocalField v)
    (ha : localValuation v a ≤ 1) (hb : localValuation v b ≤ 1)
    (hc : localValuation v c ≤ 1) (ν : ℕ)
    (hl : residueThreshold (ν+1) < localValuation v c)
    (hd : localValuation v d ≤ residueThreshold (2*ν+1)) :
    ∃ z : LocalField v, a*z^3+b*z^2+c*z+d = 0 := by
  apply cubic_strong_local_zero v a b c d ha hb hc
  refine hd.trans_lt ?_
  have hv : localValuation v c ≠ 0 := (zero_lt_iff.mp ((zero_lt_iff.mpr WithZero.exp_ne_zero).trans hl))
  have hν : residueThreshold ν ≤ localValuation v c := by
    rw [←WithZero.exp_log hv,residueThreshold,WithZero.exp_le_exp]
    rw [←WithZero.exp_log hv,residueThreshold,WithZero.exp_lt_exp] at hl
    omega
  rw [map_pow]
  apply lt_of_lt_of_le _ (pow_le_pow_left' hν 2)
  rw [residueThreshold_pow,residueThreshold,residueThreshold,WithZero.exp_lt_exp]
  omega

end SelmerRank
