import SelmerRank.HigherLocalMinors
import SelmerRank.QuarticMattuckMass
import SelmerRank.LocalPolynomialLift
import SelmerRank.RepresentationBadCosetProduct

/-! Valuation bounds for the minors witnessing the two local
discriminant certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem order_iff (x : LocalIntegers v) (hx : x ≠ 0) (n : ℕ) :
    x ∈ localResidueIdeal v n ↔ n ≤ localNatOrder v x := by
  rw [mem_localResidueIdeal,localNatOrder_val v x hx,residueThreshold,residueThreshold,
    WithZero.exp_le_exp]
  omega

theorem pivot_order (x : Fin 50 → LocalIntegers v) (a : LocalIntegers v)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (hx : pfaffianDiscriminant x ≠ 0) :
    ∃ i j k, let D := (Matrix.of ![pivotRow x i,pivotRow x j,pivotRow x k]).det
      a ≠ 0 ∧ D ≠ 0 ∧ localNatOrder v a ≤ localNatOrder v (a^3*D) ∧
        2*localNatOrder v (a^3*D) ≤ 3*localNatOrder v (pfaffianDiscriminant x) := by
  let ν := localNatOrder v (pfaffianDiscriminant x)
  have h : ¬ ∀ i j k, a^2 * (Matrix.of ![pivotRow x i,pivotRow x j,pivotRow x k]).det ∈
      localResidueIdeal v (ν+1) := fun e =>
    (Nat.not_succ_le_self ν) ((order_iff v _ hx _).mp (pivot_certificate _ x a hM e))
  push Not at h
  obtain ⟨i,j,k,h⟩ := h
  refine ⟨i,j,k,?_⟩
  let D := (Matrix.of ![pivotRow x i,pivotRow x j,pivotRow x k]).det
  have hd : a^2*D ≠ 0 := fun e => h (e ▸ zero_mem _)
  have ha : a ≠ 0 := fun e => hd (by simp [e])
  have he : D ≠ 0 := fun e => hd (by simp [e])
  have ho := mt (order_iff v _ hd _).mpr h
  rw [localNatOrder_mul_of_ne_zero v _ _ (pow_ne_zero _ ha) he,sq,
    localNatOrder_mul_of_ne_zero v _ _ ha ha] at ho
  refine ⟨ha,he,?_⟩
  rw [localNatOrder_mul_of_ne_zero v _ _ (pow_ne_zero _ ha) he,pow_succ,sq,
    localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero ha ha) ha,
    localNatOrder_mul_of_ne_zero v _ _ ha ha]
  omega


theorem span_order {α β : Fin 4 → LocalIntegers v} (ν : ℕ)
    (h : ∀ i j, α i*β j-α j*β i ∈ localResidueIdeal v (2*ν+1))
    (i : Fin 4) (hi : α i ∉ localResidueIdeal v (ν+1))
    (hmax : localValuation v (β i:LocalField v) ≤ localValuation v (α i:LocalField v)) :
    ∃ c : LocalIntegers v, ∀ j, β j-c*α j ∈ localResidueIdeal v (ν+1) := by
  have ha : α i ≠ 0 := fun e => hi (e ▸ zero_mem _)
  have ho : localNatOrder v (α i) ≤ ν := by
    have := mt (order_iff v _ ha _).mpr hi
    omega
  obtain ⟨c,hc⟩ := (localResidueIdeal_order_iff_dvd v _ ha (β i)).mp
    (by rw [mem_localResidueIdeal,←localNatOrder_val v _ ha]; exact hmax)
  refine ⟨c,fun j => ?_⟩
  have hw := h i j
  rw [hc,show α i*β j-α j*(α i*c)=α i*(β j-c*α j) by ring] at hw
  change localValuation v ((α i:LocalField v)*((β j-c*α j:LocalIntegers v):LocalField v)) ≤ _ at hw
  rw [map_mul,localNatOrder_val v _ ha] at hw
  apply le_of_mul_le_mul_left _ (show 0 < residueThreshold (localNatOrder v (α i)) by simp [residueThreshold])
  rw [residueThreshold_mul]
  exact hw.trans (residueThreshold_antitone (by omega))

theorem quadric_order (α β : Fin 4 → LocalIntegers v) (ν : ℕ)
    (h : ∀ i j, α i*β j-α j*β i ∈ localResidueIdeal v (2*ν+1)) :
    ∃ c : LocalIntegers v, (∀ j, β j-c*α j ∈ localResidueIdeal v (ν+1)) ∨
      (∀ j, α j-c*β j ∈ localResidueIdeal v (ν+1)) := by
  by_cases hα : ∀ i, α i ∈ localResidueIdeal v (ν+1)
  · exact ⟨0,Or.inr (by simpa using hα)⟩
  obtain ⟨i,hi⟩ := not_forall.mp hα
  rcases le_total (localValuation v (β i:LocalField v)) (localValuation v (α i:LocalField v)) with e|e
  · obtain ⟨c,hc⟩ := span_order v ν h i hi e
    exact ⟨c,Or.inl hc⟩
  · have hj : β i ∉ localResidueIdeal v (ν+1) := fun hh => hi (e.trans hh)
    obtain ⟨c,hc⟩ := span_order v ν (α:=β) (β:=α) (fun k l => by
      rw [show β k*α l-β l*α k=α l*β k-α k*β l by ring]
      exact h l k) i hj e
    exact ⟨c,Or.inr hc⟩

end SelmerRank.HigherRecord
