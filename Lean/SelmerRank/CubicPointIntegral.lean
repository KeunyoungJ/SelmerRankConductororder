import SelmerRank.CubicPointPole

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
namespace TernaryCubic

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem section_integral (A B : LocalField v) (hA : localValuation v A ≤ 1)
    (hB : localValuation v B ≤ 1) :
    (ofCoordinates (ternaryCubicWeierstrass A B)).IsLocalIntegral v := by
  intro i
  rw [coordinates_ofCoordinates]
  fin_cases i <;> simp [ternaryCubicWeierstrass,Valuation.map_neg,hA,hB]

theorem slope_integral (A B p q : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (hp : localValuation v p ≤ 1)
    (he : q^2=p^3+A*p+B) : (slopeModel A p q).IsLocalIntegral v := by
  let w := localValuation v
  have hq : w q ≤ 1 := by
    have hh : w q^2 ≤ 1 := by
      rw [←map_pow,he]
      exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
        (by rw [map_pow];exact pow_le_one₀ zero_le hp)
        (by rw [map_mul];exact (mul_le_of_le_one_left zero_le hA).trans hp))) hB)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le (by simpa only [one_pow] using hh)
  have h₂ : w 2 ≤ 1 := localValuation_nat_le v 2
  have hm : w (-2*q) ≤ 1 := by
    rw [map_mul,Valuation.map_neg]
    exact (mul_le_of_le_one_left zero_le h₂).trans hq
  have hn : w (-(p^2+A)) ≤ 1 := by
    rw [Valuation.map_neg]
    exact (w.map_add _ _).trans (max_le (by rw [map_pow];exact pow_le_one₀ zero_le hp) hA)
  intro i
  rw [slopeModel,coordinates_ofCoordinates]
  fin_cases i <;> first | exact hm | exact hn | simp [Valuation.map_neg,hp]

theorem pole_integral (A B p q : LocalField v)
    (hA : localValuation v A ≤ 1) (hB : localValuation v B ≤ 1) (hp : 1 < localValuation v p)
    (he : q^2=p^3+A*p+B) :
    ∃ g : Matrix (Fin 3) (Fin 3) (LocalField v), g.det ≠ 0 ∧
      ((slopeModel A p q).transform g).IsLocalIntegral v := by
  let w := localValuation v
  let t := q/p
  let r := p⁻¹
  let d := A+B*r
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hp
    exact (not_lt_of_ge zero_le) hp
  have hv := slope_pole_values v A B p q hA hB hp he
  change t ≠ 0 ∧ w t⁻¹ ≤ 1 ∧ w (t^2*r) = 1 ∧ w r ≤ 1 at hv
  obtain ⟨ht,hi,hs,hr⟩ := hv
  have ht' : q=p*t := by unfold t; field_simp
  have he' : t^2-p=r*d := by
    dsimp [d,t,r]
    field_simp
    linear_combination he
  have hA' : A=p*(t^2-p)-B*r := by
    rw [he']
    dsimp [d,r]
    field_simp
    ring
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
  obtain ⟨g,hg,he''⟩ := slope_pole_transform A B p q r t ht ht' hA'
  refine ⟨g,hg,?_⟩
  rw [he'']
  have hd : w d ≤ 1 := (w.map_add _ _).trans (max_le hA
    (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le hB).trans hr))
  have h7 : w (t^2-p) ≤ 1 := by
    rw [he',map_mul]
    exact (mul_le_of_le_one_left zero_le hr).trans hd
  have h8 : w (t^2*(t^2-p)) ≤ 1 := by
    rw [he',←mul_assoc,map_mul,hs,one_mul]
    exact hd
  have h5 : w (t*(t^2-p)) ≤ 1 := by
    rw [show t*(t^2-p) = t⁻¹*(t^2*(t^2-p)) by field_simp,map_mul]
    exact (mul_le_of_le_one_left zero_le hi).trans h8
  have h9 : w (B*(t^2*r)) ≤ 1 := by rw [map_mul,hs,mul_one]; exact hB
  intro i
  rw [poleModel,coordinates_ofCoordinates]
  have h8' : w (-(t^2*(t^2-p))) ≤ 1 := by rw [Valuation.map_neg]; exact h8
  fin_cases i <;> first | exact h5 | exact h7 | exact h8' | exact h9 | exact hi | simp [Valuation.map_neg]

end TernaryCubic

end SelmerRank
