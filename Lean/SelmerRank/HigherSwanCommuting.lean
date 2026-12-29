import SelmerRank.HigherSwanOrbit

/-! An element of order three centralizes exactly two elements of each
nontrivial higher group in the dyadic division field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "U" => nonzeroLocalTorsion v W
local notation "I" => lowerSubgroup v L 0
local notation "act" => MonoidHom.comp (localTorsionPermutation v W) (Subgroup.subtype (lowerSubgroup v L 0))

theorem swan_three_fixed (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (ρ : I) (hρ : ρ^3 = 1) : ∃ P : U, act ρ P = P := by
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_left hv] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let : Fintype U := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply Equiv.Perm.exists_fixed_point_of_prime (p:=3) (n:=1)
  · rw [←Nat.card_eq_fintype_card,hc]
    decide
  · rw [pow_one,←map_pow,hρ,map_one]

theorem swan_free_point (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (i : ℕ) (hi : 0 < i) (σ : I) (hσ : σ.val ∈ localLowerGroup v L i)
    (P : U) (hP : act σ P = P) : σ = 1 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : MulAction I U := MulAction.compHom U act
  let H := MulAction.stabilizer I P
  have hH : Nat.card H ∣ 3 := swan_axis_small v W hv hW P H fun g => g.property
  let g : H := ⟨σ,hP⟩
  have e : σ^3 = 1 := congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans hH))
  apply Subtype.ext
  apply local_lower_group_prime_to_order v L σ.val i hi hσ 3 (local_prime_unit v 3 (by rw [hv]; decide))
  intro x
  have h' : σ.val^3 = 1 := congrArg Subtype.val e
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact congrArg (fun s => s x) h'

theorem swan_commuting_two (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (ρ z σ : I) (hρ : ρ^3 = 1) (hρ' : ρ ≠ 1) (hz : z^2 = 1) (hz' : z ≠ 1)
    (i : ℕ) (hi : 0 < i) (ht : z.val ∈ localLowerGroup v L i)
    (hσ : σ.val ∈ localLowerGroup v L i) (he : ρ*σ = σ*ρ) : σ = 1 ∨ σ = z := by
  obtain ⟨P,hP⟩ := swan_three_fixed v W hv hW ρ hρ
  let Q := act σ P
  have hQ : act ρ Q = Q := by
    change act ρ (act σ P) = act σ P
    rw [←Equiv.Perm.mul_apply,←map_mul,he,map_mul,Equiv.Perm.mul_apply,hP]
  by_cases h : Q = P
  · exact Or.inl (swan_free_point v W hv hW i hi σ hσ P h)
  have hn : Q.val = -P.val := by
    by_contra h'
    exact hρ' (Subtype.ext (swan_axis_fixed v W hv hW ρ.val P Q hP hQ h h'))
  right
  symm
  apply inv_mul_eq_one.mp
  apply swan_free_point v W hv hW i hi (z⁻¹*σ)
    ((lowerSubgroup v L i).mul_mem ((lowerSubgroup v L i).inv_mem ht) hσ) P
  rw [map_mul,map_inv,Equiv.Perm.mul_apply]
  change (act z).symm Q = P
  apply (act z).symm_apply_eq.mpr
  exact Subtype.ext (hn.trans (swan_involution_perm v W hv hW z hz hz' P).symm)


theorem swan_fixed_mod_three {A : Type} [Finite A] (g : Function.End A) (hg : g^3 = 1)
    (z w : A) (hz : g z = z) (hw : g w = w) (hne : z ≠ w)
    (h : ∀ x, g x = x → x = z ∨ x = w) : Nat.card A % 3 = 2 := by
  let : Fintype A := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have he := Equiv.Perm.card_fixedPoints_modEq (p:=3) (n:=1) (f:=g) (by rw [pow_one]; exact hg)
  have hcard : Fintype.card g.fixedPoints = 2 := by
    let a : g.fixedPoints := ⟨z,hz⟩
    let b : g.fixedPoints := ⟨w,hw⟩
    have e : (Finset.univ : Finset g.fixedPoints) = {a,b} := by
      ext x
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      exact (h x.val x.property).imp Subtype.ext Subtype.ext
    rw [←Finset.card_univ,e,Finset.card_pair (fun h' => hne (congrArg Subtype.val h'))]
  rw [Nat.card_eq_fintype_card]
  have hcard' : Nat.card g.fixedPoints = 2 := by rw [Nat.card_eq_fintype_card,hcard]
  have cm [Fintype g.fixedPoints] : Fintype.card g.fixedPoints = 2 :=
    Nat.card_eq_fintype_card.symm.trans hcard'
  exact he.trans (congrArg (· % 3) cm)

theorem swan_commuting_mod (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (ρ z : I) (hρ : ρ^3 = 1) (hρ' : ρ ≠ 1) (hz : z^2 = 1) (hz' : z ≠ 1)
    (i : ℕ) (hi : 0 < i) (ht : z.val ∈ localLowerGroup v L i) :
    Nat.card (lowerSubgroup v L i) % 3 = 2 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let H := lowerSubgroup v L i
  let inI : H → I := fun x => ⟨x.val,local_lower_subgroup_le v L 0 i (Nat.zero_le _) x.property⟩
  let g : Function.End H := fun x => ⟨(ρ * inI x * ρ⁻¹).val,swan_conjugate v L (inI x) ρ i x.property⟩
  let t : H := ⟨z.val,ht⟩
  have hg : g^3 = 1 := by
    funext x
    apply Subtype.ext
    change (ρ * (ρ * (ρ * inI x * ρ⁻¹) * ρ⁻¹) * ρ⁻¹).val = (inI x).val
    rw [show ρ * (ρ * (ρ * inI x * ρ⁻¹) * ρ⁻¹) * ρ⁻¹ = ρ^3 * inI x * (ρ^3)⁻¹ by simp [pow_succ,mul_assoc],
      hρ,one_mul,inv_one,mul_one]
  apply swan_fixed_mod_three g hg 1 t
  · apply Subtype.ext
    change (ρ * 1 * ρ⁻¹).val = (1:I).val
    rw [mul_one,mul_inv_cancel]
  · apply Subtype.ext
    change (ρ * z * ρ⁻¹).val = z.val
    rw [←swan_central v W hv hW z ρ hz hz',mul_assoc,mul_inv_cancel,mul_one]
  · exact fun e => hz' (Subtype.ext (congrArg (fun a : H => a.val) e.symm))
  · intro x hx
    have he : ρ * inI x * ρ⁻¹ = inI x := Subtype.ext (congrArg (fun a : H => a.val) hx)
    have e : ρ * inI x = inI x * ρ := by
      calc
        ρ * inI x = (ρ * inI x * ρ⁻¹) * ρ := by rw [mul_assoc (ρ * inI x),inv_mul_cancel,mul_one]
        _ = inI x * ρ := congrArg (· * ρ) he
    rcases swan_commuting_two v W hv hW ρ z (inI x) hρ hρ' hz hz' i hi ht x.property e with a | a
    · exact Or.inl (Subtype.ext (congrArg (fun y : I => y.val) a))
    · exact Or.inr (Subtype.ext (congrArg (fun y : I => y.val) a))

end SelmerRank.HigherRecord
