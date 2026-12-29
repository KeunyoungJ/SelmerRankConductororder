import SelmerRank.HigherSwanThreeOrbit

/-! Inertia of order six contains a reflection of the three nonzero two-torsion points. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0
local notation "U" => nonzeroLocalTorsion v W
local notation "act" => MonoidHom.comp (localTorsionPermutation v W) (Subgroup.subtype (lowerSubgroup v L 0))

theorem swan_three_reflection (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (σ : I) (hσ : σ^3 = 1) (hn : σ ≠ 1) (hc : Nat.card I = 6) :
    ∃ (P : U) (ρ : I), act σ P ≠ P ∧ act ρ P = P ∧
      ρ ≠ 1 ∧ ρ^2 = 1 ∧ σ*ρ = ρ*σ⁻¹ := by
  have ht := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_right (by omega)] at ht
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [ht]; decide)
  obtain ⟨P,hP⟩ := swan_three_moved v W σ hn
  obtain ⟨ρ,hρ,hf⟩ := swan_three_stabilizer v W hv hW P hc
  let Q := act σ P
  let R := act σ Q
  have hR : act σ R = P := by
    dsimp only [R,Q]
    rw [←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←map_mul,←map_mul,←pow_two,
      ←pow_succ,hσ,map_one]
    rfl
  have h₁ : P ≠ Q := hP.symm
  have h₂ : P ≠ R := fun e => hP (by rw [e,hR,e.symm])
  have h₃ : Q ≠ R := fun e => h₁ (by rw [e]; exact hR.symm.trans (congrArg (act σ) e.symm))
  have hsur : ∀ x : U, x = P ∨ x = Q ∨ x = R := by
    let f : Fin 3 → U := ![P,Q,R]
    have he : Function.Injective f := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f,h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm]
    intro x
    obtain ⟨i,rfl⟩ := (he.bijective_of_nat_card_le (by rw [ht,Nat.card_fin]; decide)).2 x
    fin_cases i <;> simp [f]
  have hq : act ρ Q = R := by
    rcases hsur (act ρ Q) with e|e|e
    · exact (h₁ ((act ρ).injective (hf.trans e.symm))).elim
    · have he : act ρ R = R := by
        rcases hsur (act ρ R) with a|a|a
        · exact (h₂ ((act ρ).injective (hf.trans a.symm))).elim
        · exact (h₃ ((act ρ).injective (e.trans a.symm))).elim
        · exact a
      exfalso
      apply hρ
      apply Subtype.ext
      apply local_torsion_perm_faithful v W
      apply Equiv.ext
      intro x
      rcases hsur x with rfl|rfl|rfl
      · exact hf
      · exact e
      · exact he
    · exact e
  have hr : act ρ R = Q := by
    rcases hsur (act ρ R) with e|e|e
    · exact (h₂ ((act ρ).injective (hf.trans e.symm))).elim
    · exact e
    · exact (h₃ ((act ρ).injective (hq.trans e.symm))).elim
  refine ⟨P,ρ,hP,hf,hρ,?_,?_⟩
  · apply Subtype.ext
    apply local_torsion_perm_faithful v W
    apply Equiv.ext
    intro x
    change act (ρ^2) x = x
    rw [pow_two,map_mul,Equiv.Perm.mul_apply]
    rcases hsur x with rfl|rfl|rfl
    · rw [hf,hf]
    · rw [hq,hr]
    · rw [hr,hq]
  · apply (local_torsion_perm_injective v W).comp Subtype.val_injective
    change act (σ*ρ) = act (ρ*σ⁻¹)
    rw [map_mul,map_mul,map_inv]
    apply Equiv.ext
    intro x
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    rcases hsur x with e|e|e
    · rw [e,hf,show (act σ)⁻¹ P = R from (act σ).symm_apply_eq.mpr hR.symm,hr]
    · rw [e,hq,hR,show (act σ)⁻¹ Q = P from (act σ).symm_apply_apply P,hf]
    · rw [e,hr,show (act σ)⁻¹ R = Q from (act σ).symm_apply_apply Q,hq]

end SelmerRank.HigherRecord

