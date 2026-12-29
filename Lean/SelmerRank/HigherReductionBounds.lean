import SelmerRank.HigherReductionChord

/-! Valuation estimates for divided differences and the normalized
slope and intercept of a chord through two points at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A)
local notation "w" => A.valuation
local notation "E" => W.map A.subtype

theorem reduction_pole_chart (x y : L) (h : (E).toAffine.Equation x y)
    (hxy : ¬(x ∈ A ∧ y ∈ A)) :
    y ≠ 0 ∧ w (x/y) < 1 ∧ w y⁻¹ = w (x/y)^3 := by
  obtain ⟨hx,hy,he⟩ := reduction_pole_orders A W x y h hxy
  have hn : w y ≠ 0 := (zero_lt_one.trans (hx.trans hy)).ne'
  refine ⟨(w).ne_zero_iff.mp hn,?_,?_⟩
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.mpr hn)).mpr hy
  · rw [map_inv₀,map_div₀,div_pow,←he,pow_succ _ 2]
    rw [div_mul_eq_div_div,div_self (pow_ne_zero 2 hn),one_div]

theorem formal_valuation_bounds (t z u v : L) (M : A.ValueGroup) (hM : M < 1)
    (ht : w t ≤ M) (hu : w u ≤ M) (hz : w z ≤ M^3) (hv : w v ≤ M^3) :
    w (formalD E u z v) = 1 ∧ w (formalN E t z u) ≤ M^2 := by
  have hm : M ≤ 1 := hM.le
  have h₂ : M^2 ≤ M := by rw [pow_two]; exact mul_le_of_le_one_right zero_le hm
  have h₃ : M^3 ≤ M^2 := by rw [pow_succ _ 2]; exact mul_le_of_le_one_right zero_le hm
  have hz' := hz.trans (h₃.trans h₂)
  have hv' := hv.trans (h₃.trans h₂)
  have hzu : w (z+v) ≤ M := (w).map_add_le hz' hv'
  have hq : w (z^2+z*v+v^2) ≤ M^2 := by
    apply (w).map_add_le ((w).map_add_le ?_ ?_) ?_
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le hz' _
    · rw [map_mul,pow_two]; exact mul_le_mul' hz' hv'
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le hv' _
  have hC (a : A) (x : L) : w ((a:L)*x) ≤ w x := by
    rw [map_mul]; exact mul_le_of_le_one_left zero_le (A.valuation_le_one a)
  constructor
  · have he : w ((W.a₁:L)*u+(W.a₃:L)*(z+v)-(W.a₂:L)*u^2-(W.a₄:L)*u*(z+v)-
        (W.a₆:L)*(z^2+z*v+v^2)) ≤ M := by
      apply (w).map_sub_le ((w).map_sub_le ((w).map_sub_le ((w).map_add_le ?_ ?_) ?_) ?_) ?_
      · exact (hC _ _).trans hu
      · exact (hC _ _).trans hzu
      · apply (hC W.a₂ (u^2)).trans
        rw [map_pow]
        exact (pow_le_pow_left₀ zero_le hu _).trans h₂
      · rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (hzu.trans hm)).trans ((hC W.a₄ _).trans hu)
      · exact (hC _ _).trans (hq.trans h₂)
    rw [show formalD E u z v = 1+((W.a₁:L)*u+(W.a₃:L)*(z+v)-(W.a₂:L)*u^2-
      (W.a₄:L)*u*(z+v)-(W.a₆:L)*(z^2+z*v+v^2)) by
        simp [formalD]; ring]
    rw [(w).map_add_eq_of_lt_left (he.trans_lt (by rw [map_one]; exact hM)),map_one]
  · unfold formalN
    apply (w).map_sub_le ((w).map_sub_le ((w).map_sub_le ?_ ?_) ?_) ?_
    · exact (hC W.a₁ z).trans (hz.trans h₃)
    · apply (w).map_add_le ((w).map_add_le ?_ ?_) ?_
      · rw [map_pow]; exact pow_le_pow_left₀ zero_le ht _
      · rw [map_mul,pow_two]; exact mul_le_mul' ht hu
      · rw [map_pow]; exact pow_le_pow_left₀ zero_le hu _
    · rw [map_mul,pow_two]
      exact mul_le_mul' ((hC W.a₂ (t+u)).trans ((w).map_add_le ht hu)) hz'
    · exact (hC W.a₄ (z^2)).trans (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hz' _)

theorem formal_slope_bound (x y u v : L) (h : (E).toAffine.Equation x y)
    (h' : (E).toAffine.Equation u v) (hx : ¬(x ∈ A ∧ y ∈ A)) (hu : ¬(u ∈ A ∧ v ∈ A))
    (hn : ¬(x=u ∧ y=(E).toAffine.negY u v)) :
    let m := (E).toAffine.slope x u y v
    let b := y-m*x
    let M := max (w (x/y)) (w (u/v))
    M < 1 ∧ b ≠ 0 ∧ w (m/b) ≤ M^2 ∧ w b⁻¹ ≤ M^3 := by
  intro m b M
  obtain ⟨hy,ht,hz⟩ := reduction_pole_chart A W x y h hx
  obtain ⟨hv,ht',hz'⟩ := reduction_pole_chart A W u v h' hu
  have hM : M < 1 := max_lt ht ht'
  have h₁ : w (x/y) ≤ M := le_max_left _ _
  have h₂ : w (u/v) ≤ M := le_max_right _ _
  have h₃ := hz.trans_le (pow_le_pow_left₀ zero_le h₁ 3)
  have h₄ := hz'.trans_le (pow_le_pow_left₀ zero_le h₂ 3)
  obtain ⟨hd,he⟩ := formal_valuation_bounds A W _ _ _ _ M hM h₁ h₂ h₃ h₄
  have hc : formalD E (u/v) y⁻¹ v⁻¹ * m = formalN E (x/y) y⁻¹ (u/v) * b :=
    formal_chord E x y u v hy hv h h' hn
  have hb : b ≠ 0 := by
    intro e
    rw [e,mul_zero] at hc
    have hm : m = 0 := (mul_eq_zero.mp hc).resolve_left
      (fun hz => one_ne_zero (hd.symm.trans (hz ▸ map_zero _)))
    exact hy (by rw [show b = y-m*x from rfl,hm,zero_mul,sub_zero] at e; exact e)
  have hd₀ : formalD E (u/v) y⁻¹ v⁻¹ ≠ 0 := fun e => one_ne_zero (hd.symm.trans (e ▸ map_zero _))
  have hm : w (m/b) ≤ M^2 := by
    rw [show m/b = formalN E (x/y) y⁻¹ (u/v) / formalD E (u/v) y⁻¹ v⁻¹ from by
      rw [div_eq_div_iff hb hd₀,mul_comm m,hc],
      map_div₀,hd,div_one]
    exact he
  refine ⟨hM,hb,hm,?_⟩
  rw [show b⁻¹ = y⁻¹ + (m/b)*(x/y) from by
    field_simp
    unfold b
    ring]
  apply (w).map_add_le h₃
  rw [map_mul,pow_succ _ 2]
  exact mul_le_mul' hm h₁


end SelmerRank.HigherRecord
