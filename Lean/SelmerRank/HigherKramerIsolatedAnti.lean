import SelmerRank.HigherKramerTangentTest

/-! A conjugate pair acquired by the ramified extension
has trivial corrected discriminant bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

theorem kramer_isolated_anti (hL : TameIsolatedSign R) : TameAntiSign R := by
  intro v p a
  let F := LocalField v
  let w := localValuation v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro r h hd _ _ hD hT hC'
  obtain ⟨t,ht⟩ := hT
  let D := -3*r^2-4*(p.1:F)
  have hn : D ≠ 0 := fun e => hD 0 (by change (0:F)^2 = D; rw [e,zero_pow (by decide)])
  let z := Units.mk0 D hn
  have ht' : t ≠ 0 := fun e => hn (by unfold D; rw [ht,e,zero_pow (by decide),mul_zero])
  obtain ⟨b,hb,he,hx⟩ := kramer_isolated_scale v p a r hd hD hC'
  have hv := kramer_tame_six v hd.2.2.2.1
  have hB := kramer_isolated_unit v hv r b (hb.elim (fun e => e ▸ one_ne_zero)
    (fun e => e ▸ (finiteUnitsMap v a).ne_zero)) he
  have hu : b = if w r = 1 then 1 else (finiteUnitsMap v a).val := by
    rcases hb with hb|hb
    · rw [hb,map_one] at he
      rw [he,ite_eq_left rfl,hb]
    · have ha : w (finiteUnitsMap v a).val = WithZero.exp (-1) := by
        change w (algebraMap K F a.val) = _
        rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,hd.2.2.1]
      rw [hb,ha] at he
      rw [hb,he,ite_eq_right (by exact fun e => (by decide : (-1:ℤ) ≠ 0) (WithZero.exp_injective (e.trans WithZero.exp_zero.symm)))]
  let x := if w r = 1 then r else r/(finiteUnitsMap v a).val
  let A := if w r = 1 then (p.1:F) else (p.1:F)/(finiteUnitsMap v a).val^2
  have h₁ : x = r/b := by unfold x; rw [hu]; split <;> simp
  have h₂ : A = (p.1:F)/b^2 := by unfold A; rw [hu]; split <;> simp
  have hb' : b ≠ 0 := hb.elim (fun e => e ▸ one_ne_zero) (fun e => e ▸ (finiteUnitsMap v a).ne_zero)
  have h₃ : (3*x)^2 - 4*(3*x^2+A) = (finiteUnitsMap v a).val*(t/b)^2 := by
    rw [h₁,h₂,div_pow]
    field_simp
    linear_combination ht
  have h₄ : w ((3*x)^2 - 4*(3*x^2+A)) < 1 := by
    rw [h₃,div_pow,←mul_div_assoc,map_div₀,map_pow,div_lt_iff₀ (pow_pos ((w).pos_iff.mpr hb') _),one_mul,←ht]
    exact hx
  have h₅ : ¬ (2:ℤ) ∣ completionOrder v ((3*x)^2 - 4*(3*x^2+A)) := by
    rw [h₃]
    exact kramer_parameter_odd v a hd.2.2.1 _ (div_ne_zero ht' hb')
  have h₆ : normBit (finiteUnitsMap v a) (-z) = 0 := by
    rw [normBit_eq_zero]
    exact ⟨0,t,by rw [zero_pow (by decide),zero_sub,Units.val_neg]; exact congrArg Neg.neg ht.symm⟩
  dsimp only
  rw [kramer_isolated_disc v p a r hd z rfl,h₆,add_zero,hL v p a r b hd hb he hx]
  change (if ∃ u : F, u^2 = 3*x^2+A ∧ ∃ m : F, m^2 = 3*x+2*u then (1:ZMod 2) else 0) = _
  rw [kramer_tangent_test v hv (3*x) _ (by rw [h₁]; rw [(w).map_neg] at hB; exact hB) h₄ h₅,h₁]

end SelmerRank.HigherRecord

