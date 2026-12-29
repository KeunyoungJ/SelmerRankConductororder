import SelmerRank.HigherReductionThird

/-! The parameters of points reducing to the origin are additive up
to an error bounded by the square of the larger parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A)
local notation "w" => A.valuation
local notation "E" => W.map A.subtype
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map A.subtype))

theorem formal_add_chart (x y u v : L) (h : (E).toAffine.Equation x y)
    (h' : (E).toAffine.Equation u v) (hx : ¬(x ∈ A ∧ y ∈ A)) (hu : ¬(u ∈ A ∧ v ∈ A))
    (hn : ¬(x=u ∧ y=(E).toAffine.negY u v)) :
    let m := (E).toAffine.slope x u y v
    let p := (E).toAffine.addX x u m
    let q := (E).toAffine.negAddY x u y m
    let M := max (w (x/y)) (w (u/v))
    ¬(p ∈ A ∧ (E).toAffine.negY p q ∈ A) ∧
      w (p/((E).toAffine.negY p q) - (x/y + u/v)) ≤ M^2 ∧
      w (p/((E).toAffine.negY p q)) ≤ M := by
  intro m p q M
  obtain ⟨hq,he⟩ := formal_third A W x y u v h h' hx hu hn
  obtain ⟨hM,hb,hr,hs⟩ := formal_slope_bound A W x y u v h h' hx hu hn
  change M < 1 at hM
  let b := y-m*x
  change b ≠ 0 at hb
  have h₂ : M^2 ≤ M := by rw [pow_two]; exact mul_le_of_le_one_right zero_le hM.le
  have hp : w (p/q) ≤ M := by
    rw [show p/q = (x/y+u/v+p/q)-(x/y+u/v) by ring]
    exact (w).map_sub_le (he.trans h₂) ((w).map_add_le (le_max_left _ _) (le_max_right _ _))
  change q ≠ 0 at hq
  have hq' : w q⁻¹ ≤ M^3 := by
    rw [show q⁻¹ = b⁻¹ - (m/b)*(p/q) from by
      field_simp
      rw [show q = m*p+b from by unfold q b; rw [Affine.negAddY]; ring]
      ring]
    apply (w).map_sub_le hs
    rw [map_mul,pow_succ _ 2]
    exact mul_le_mul' hr hp
  obtain ⟨hn',he',hp'⟩ := formal_neg A W p q hq M hM hp hq'
  refine ⟨hn',?_,hp'⟩
  rw [show p/((E).toAffine.negY p q) - (x/y + u/v) =
      (p/((E).toAffine.negY p q) + p/q) - (x/y+u/v+p/q) by ring]
  exact (w).map_sub_le he' he

theorem formal_vertical (x y v : L) (h : (E).toAffine.Equation x y)
    (h' : (E).toAffine.Equation x v) (hx : ¬(x ∈ A ∧ y ∈ A)) (hu : ¬(x ∈ A ∧ v ∈ A))
    (hn : y=(E).toAffine.negY x v) :
    w (x/y+x/v) ≤ max (w (x/y)) (w (x/v)) ^ 2 := by
  obtain ⟨hy,ht,_⟩ := reduction_pole_chart A W x y h hx
  obtain ⟨hv,ht',hz'⟩ := reduction_pole_chart A W x v h' hu
  have h₃ : w v⁻¹ ≤ w (x/v) := by
    rw [hz',pow_succ _ 2]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ht'.le)
  rw [show x/y+x/v = -(x/y)*((W.a₁:L)*(x/v)+(W.a₃:L)*v⁻¹) from by
    rw [Affine.negY] at hn
    change y = -v-(W.a₁:L)*x-(W.a₃:L) at hn
    field_simp
    linear_combination x*hn,
    map_mul,Valuation.map_neg,pow_two]
  apply mul_le_mul' (le_max_left _ _)
  apply (w).map_add_le
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₁)).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (A.valuation_le_one W.a₃)).trans
      (h₃.trans (le_max_right _ _))

def reductionParam : P → L
  | .zero => 0
  | .some x y _ => x/y

variable [W.IsElliptic]

theorem reduction_kernel_iff (x y : L) (h : (E).toAffine.Nonsingular x y) :
    pointReduction A W (.some x y h) = 0 ↔ ¬(x ∈ A ∧ y ∈ A) := by
  constructor
  · intro e b
    obtain ⟨hh,he⟩ := pointReduction_some_integral A W h b.1 b.2
    exact Affine.Point.some_ne_zero hh (he.symm.trans e)
  · exact pointReduction_some_nonintegral A W h

theorem reduction_param_small (Q : P) (h : pointReduction A W Q = 0) :
    w (reductionParam A W Q) < 1 ∧ (Q ≠ 0 → reductionParam A W Q ≠ 0) := by
  cases Q with
  | zero =>
    exact ⟨by rw [reductionParam,map_zero]; exact zero_lt_one,fun e => (e rfl).elim⟩
  | some x y hn =>
    have hxy := (reduction_kernel_iff A W x y hn).mp h
    obtain ⟨hy,ht,_⟩ := reduction_pole_chart A W x y hn.1 hxy
    have hx := (reduction_pole_orders A W x y hn.1 hxy).1
    exact ⟨ht,fun _ => div_ne_zero ((w).ne_zero_iff.mp (zero_lt_one.trans hx).ne') hy⟩

theorem reduction_kernel_add (Q R : P) (hq : pointReduction A W Q = 0)
    (hr : pointReduction A W R = 0) :
    let t := reductionParam A W Q
    let u := reductionParam A W R
    let M := max (w t) (w u)
    pointReduction A W (Q+R) = 0 ∧ w (reductionParam A W (Q+R)-(t+u)) ≤ M^2 ∧
      w (reductionParam A W (Q+R)) ≤ M := by
  cases Q with
  | zero => simp [reductionParam,hr,←Affine.Point.zero_def]
  | some x y h =>
    cases R with
    | zero => simp [reductionParam,hq,←Affine.Point.zero_def]
    | some u v h' =>
      intro t l M
      have hx := (reduction_kernel_iff A W x y h).mp hq
      have hu := (reduction_kernel_iff A W u v h').mp hr
      by_cases hn : x=u ∧ y=(E).toAffine.negY u v
      · obtain ⟨rfl,he⟩ := hn
        rw [Affine.Point.add_of_Y_eq rfl he,pointReduction_zero,show reductionParam A W 0 = 0 from rfl,zero_sub,
          Valuation.map_neg,map_zero]
        exact ⟨rfl,formal_vertical A W _ _ _ h.1 h'.1 hx hu he,zero_le⟩
      rw [Affine.Point.add_some hn]
      obtain ⟨ha,hb,hc⟩ := formal_add_chart A W x y u v h.1 h'.1 hx hu hn
      exact ⟨pointReduction_some_nonintegral A W _ ha,hb,hc⟩


theorem reduction_nsmul (Q : P) (h : pointReduction A W Q = 0) (m : ℕ) :
    let t := reductionParam A W Q
    pointReduction A W (m • Q) = 0 ∧ w (reductionParam A W (m • Q) - m • t) ≤ (w t)^2 ∧
      w (reductionParam A W (m • Q)) ≤ w t := by
  intro t
  induction m with
  | zero => simp [show reductionParam A W 0 = 0 from rfl,pointReduction_zero]
  | succ m ih =>
    rw [succ_nsmul,succ_nsmul]
    obtain ⟨he,hb,hc⟩ := reduction_kernel_add A W _ _ ih.1 h
    have hi : w (reductionParam A W (m • Q)) ≤ w (reductionParam A W Q) := ih.2.2
    rw [max_eq_right hi] at hb hc
    refine ⟨he,?_,hc⟩
    rw [show reductionParam A W (m • Q + Q) - (m • t + t) =
      (reductionParam A W (m • Q + Q) - (reductionParam A W (m • Q)+t)) +
        (reductionParam A W (m • Q)-m • t) by ring]
    exact (w).map_add_le hb ih.2.1

theorem reduction_kernel_torsion (Q : P) (h : pointReduction A W Q = 0)
    (m : ℕ) (hm : (m:IsLocalRing.ResidueField A) ≠ 0) (ht : m • Q = 0) :
    Q = 0 := by
  by_contra hn
  obtain ⟨hs,hr⟩ := reduction_param_small A W Q h
  have hunit : w (m:L) = 1 := by
    rw [←map_natCast A.subtype]
    exact (A.valuation_eq_one_iff (m:A)).mp
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [map_natCast]; exact hm))
  have he := (reduction_nsmul A W Q h m).2.1
  rw [ht,show reductionParam A W 0 = 0 from rfl,zero_sub,Valuation.map_neg,nsmul_eq_mul,
    map_mul,hunit,one_mul,pow_two] at he
  exact (mul_lt_of_lt_one_right ((w).pos_iff.mpr (hr hn)) hs).not_ge he


end SelmerRank.HigherRecord
