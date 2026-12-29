import SelmerRank.HigherKramerPairCriterion

/-! For a nonsquare pair, even order detects the class of
the separated distance, and odd order detects its negative. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerHalfTestChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_half_test (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (B D : F) (hB : w B = 1)
    (hn : ∀ z : QuadraticField (finiteUnitsMap v d) h, z^2 ≠ algebraMap F _ D) :
    (∀ z : F, w z^2 ≤ w D →
      (∃ y : QuadraticField (finiteUnitsMap v d) h, y^2 = algebraMap F _ (B*(z^2-D))) →
      ∃ t : F, t^2 = z^2-D) ↔
    (if (2:ℤ) ∣ completionOrder v D then (∃ z : F, z^2 = B) else (∃ z : F, z^2 = -B)) := by
  let L := QuadraticField (finiteUnitsMap v d) h
  let i := algebraMap F L
  have hD : D ≠ 0 := fun e => hn 0 (by rw [e,map_zero,zero_pow (by decide)])
  have hb : B ≠ 0 := (w).ne_zero_iff.mp (hB.trans_ne one_ne_zero)
  have hu (z : F) : z^2-D ≠ 0 := fun e => hn (i z) (by rw [←map_pow,sub_eq_zero.mp e])
  have h₁ (z : F) (hz : w z^2 ≤ w D) : w (z^2-D) = w D := by
    by_cases h₀ : w z^2 < w D
    case neg =>
      have hh := le_antisymm hz (not_lt.mp h₀)
      have hT : w (z^2-D) ≤ w D := by
        exact ((w).map_sub _ _).trans (max_le (by rw [map_pow]; exact hz) le_rfl)
      apply le_antisymm hT
      by_contra! h
      obtain ⟨y,hy⟩ := kramer_square_perturb v hv z (z^2-D) (by rw [hh]; exact h)
      exact hn (i y) (by rw [←map_pow,hy,sub_sub_cancel])
    rw [sub_eq_add_neg,(w).map_add_eq_of_lt_right (by rw [map_pow,(w).map_neg]; exact h₀),(w).map_neg]
  by_cases ho : (2:ℤ) ∣ completionOrder v D
  · rw [ite_eq_left ho]
    constructor
    · intro H
      obtain ⟨z,hz,hq⟩ := kramer_pair_translate v hv d he h D hn ho
      by_contra! he'
      have h' : ∃ y : L, y^2 = i (B*(z^2-D)) := (kramer_sq_product v hv d he h B _ hb (hu z)).mpr
        (iff_of_false (fun ⟨y,hy⟩ => kramer_odd_lift v d he h B hB he' y hy) (fun ⟨y,hy⟩ => hq y hy))
      obtain ⟨t,ht⟩ := H z hz h'
      exact hq (i t) (by rw [←map_pow,ht])
    · rintro ⟨u,hu'⟩ z hz hy
      have hq := (kramer_sq_product v hv d he h B _ hb (hu z)).mp hy
      exact (kramer_base_even v d he h _ (hu z) (by rw [completionOrder,h₁ z hz]; exact ho)).mp
        (hq.mp ⟨i u,by rw [←map_pow,hu']⟩)
  rw [ite_eq_right ho]
  have h₂ (z : F) (hz : w z^2 ≤ w D) : ∃ t : F, t ≠ 0 ∧ z^2-D = (-D)*t^2 := by
    have he' : w z^2 < w D := by
      by_contra! e
      apply ho
      rw [completionOrder,←le_antisymm hz e,WithZero.log_pow,nsmul_eq_mul]
      omega
    obtain ⟨_,t,ht,ht'⟩ := kramer_near_unit v hv 1 (z^2/(-D)) (map_one _)
      (by rw [map_div₀,map_pow,(w).map_neg,div_lt_iff₀ ((w).pos_iff.mpr hD),one_mul]; exact he')
    refine ⟨t,ht,?_⟩
    rw [one_mul] at ht'
    rw [←ht']
    field_simp
    ring
  have h₃ : (∃ y : L, y^2 = i (B*(-D))) ↔ ¬ ∃ z : F, z^2 = -B := by
    rw [show B*(-D) = (-B)*D by ring,kramer_sq_product v hv d he h _ _ (neg_ne_zero.mpr hb) hD]
    have hN : ¬ ∃ y : L, y^2 = i D := fun ⟨y,hy⟩ => hn y hy
    have h₄ : (∃ y : L, y^2 = i (-B)) ↔ ∃ z : F, z^2 = -B :=
      kramer_base_even v d he h _ (neg_ne_zero.mpr hb) (by rw [completionOrder,(w).map_neg,hB,WithZero.log_one]; decide)
    rw [h₄]
    tauto
  constructor
  · intro H
    by_contra h'
    have hy := h₃.mpr h'
    obtain ⟨t,ht⟩ := H 0 (by rw [map_zero,zero_pow (by decide)]; exact zero_le)
      (by rw [zero_pow (by decide),zero_sub]; exact hy)
    apply ho
    rw [zero_pow (by decide),zero_sub] at ht
    rw [completionOrder,←(w).map_neg,←ht,map_pow,WithZero.log_pow,nsmul_eq_mul]
    omega
  · intro H z hz hy
    obtain ⟨t,ht,ht'⟩ := h₂ z hz
    rw [ht',←mul_assoc,map_mul,map_pow,kramer_sq_mul _ _ ((map_ne_zero i).mpr ht)] at hy
    exact (h₃.mp hy H).elim

end SelmerRank.HigherRecord

