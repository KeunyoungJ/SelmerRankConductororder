import SelmerRank.HigherSwanChange
import SelmerRank.HigherSwanWildGroup

/-! The last nontrivial higher ramification group is of order two. Its nonidentity
element is the unique involution of inertia and lies in every nontrivial higher group. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v

theorem swan_higher_involution (hv : residueCharacteristic v = 2) (i : ℕ) (hi : 0 < i)
    (h : ∃ σ ∈ localLowerGroup v L i, σ ≠ 1) :
    ∃ σ : I, σ.val ∈ localLowerGroup v L i ∧ σ^2 = 1 ∧ σ ≠ 1 := by
  let H := lowerSubgroup v L i
  have hp : IsPGroup 2 H := hv ▸ local_lower_p_group v L i hi
  have hc : 2 ∣ Nat.card H := by
    apply hp.card_eq_or_dvd.resolve_left
    intro hn
    obtain ⟨σ,hs,hσ⟩ := h
    have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hn).1
    exact hσ (congrArg Subtype.val (Subsingleton.elim (⟨σ,hs⟩ : H) 1))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' (G:=H) 2 hc
  let z : I := ⟨σ.val,local_lower_subgroup_le v L 0 i (Nat.zero_le _) σ.property⟩
  refine ⟨z,σ.property,?_,?_⟩
  · apply Subtype.ext
    exact congrArg (fun x : H => x.val) (by rw [←hσ,pow_orderOf_eq_one] : σ^2 = 1)
  · intro he
    have h' : σ = 1 := Subtype.ext (congrArg (fun x : I => x.val) he)
    rw [h',orderOf_one] at hσ
    exact (by decide : (1:ℕ) ≠ 2) hσ

theorem swan_last_depth (h : ∃ σ ∈ localLowerGroup v L 1, σ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (∃ σ ∈ localLowerGroup v L n, σ ≠ 1) ∧
      ∀ σ ∈ localLowerGroup v L (n+1), σ = 1 := by
  have he : ∃ m : ℕ, ∀ σ ∈ localLowerGroup v L m, σ = 1 := (local_lower_eventual v L).exists
  let m := Nat.find he
  have hm : 1 < m := by
    by_contra hn
    obtain ⟨σ,hσ,hne⟩ := h
    exact hne (Nat.find_spec he σ (local_lower_subgroup_le v L _ _ (not_lt.mp hn) hσ))
  refine ⟨m-1,by omega,?_,?_⟩
  · by_contra hn
    push Not at hn
    exact Nat.find_min he (show m-1 < m by omega) hn
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact Nat.find_spec he

theorem swan_last_involution (hv : residueCharacteristic v = 2) (n : ℕ) (hn : 0 < n)
    (h : ∀ σ ∈ localLowerGroup v L (n+1), σ = 1)
    (σ : I) (hσ : σ.val ∈ localLowerGroup v L n) : σ^2 = 1 := by
  obtain ⟨π,_,hπ⟩ := swan_uniformizer v L
  apply Subtype.ext
  exact h _ (swan_jump_last v L π hπ σ n hn hσ (swan_two_maximal v L hv))


omit [FiniteDimensional (LocalField v) L] in
theorem swan_dyadic_last (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (h : ∃ σ ∈ localLowerGroup v (localDivisionField v W) 1, σ ≠ 1) :
    ∃ (n : ℕ) (z : lowerSubgroup v (localDivisionField v W) 0),
      0 < n ∧ z^2 = 1 ∧ z ≠ 1 ∧
      (∀ i, i ≤ n → z.val ∈ localLowerGroup v (localDivisionField v W) i) ∧
      (∀ i, n < i → ∀ σ ∈ localLowerGroup v (localDivisionField v W) i, σ = 1) ∧
      (∀ σ ∈ localLowerGroup v (localDivisionField v W) n, σ = 1 ∨ σ = z.val) := by
  let D := localDivisionField v W
  let : FiniteDimensional F D := local_division_field_finite v W hW
  obtain ⟨n,hn,he,h₀⟩ := swan_last_depth v D h
  obtain ⟨z,hz,hs,hz'⟩ := swan_higher_involution v D hv n hn he
  refine ⟨n,z,hn,hs,hz',fun i hi => local_lower_subgroup_le v D i n hi hz,
    fun i hi σ hσ => h₀ σ (local_lower_subgroup_le v D (n+1) i hi hσ),?_⟩
  intro σ hσ
  by_cases hσ' : σ = 1
  · exact Or.inl hσ'
  let ρ : lowerSubgroup v D 0 := ⟨σ,local_lower_subgroup_le v D 0 n (Nat.zero_le _) hσ⟩
  have e : ρ^2 = 1 := swan_last_involution v D hv n hn h₀ ρ hσ
  exact Or.inr (congrArg Subtype.val (swan_involution_single v W hv hW ρ z e
    (fun he' => hσ' (congrArg Subtype.val he')) hs hz'))


omit [FiniteDimensional (LocalField v) L] in
theorem swan_dyadic_no_fixed (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (i : ℕ) (hi : 0 < i)
    (h : ∃ σ ∈ localLowerGroup v (localDivisionField v W) i, σ ≠ 1) :
    Nat.card (localFixedTorsion v W i) = 1 := by
  let D := localDivisionField v W
  let : FiniteDimensional F D := local_division_field_finite v W hW
  obtain ⟨z,hz,hs,hz'⟩ := swan_higher_involution v D hv i hi h
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0,(localFixedSubgroup v W i).zero_mem⟩,fun x => Subtype.ext ?_⟩
  have hp := x.property.1
  rw [auxiliaryPrime,ite_eq_left hv] at hp
  have he := x.property.2 z.val hz
  have ht : -x.val = x.val := by
    apply Eq.trans _ he
    apply Eq.symm
    have hh : ∀ (Q : (W⁄(localDivisionField v W)).toAffine.Point), 3 • Q = 0 →
        Affine.Point.map (W':=W.toAffine) z.val.toAlgHom Q = -Q := by
      intro Q hq
      have e := swan_involution_action v W hv hW z hs hz' Q
      let : DecidableEq (localDivisionField v W) := swanDecidable v (localDivisionField v W)
      have hq' : 3 • Q = 0 := by
        convert hq using 1
        congr 9
        all_goals exact Subsingleton.elim _ _
      convert e hq' using 1
      all_goals congr 9
      all_goals exact Subsingleton.elim _ _
    exact hh _ hp
  have h₂ : x.val+x.val = 0 := by nth_rw 1 [←ht]; exact neg_add_cancel _
  rw [show (3:ℕ) = 2+1 from rfl,add_nsmul,two_nsmul,one_nsmul,h₂,zero_add] at hp
  exact hp

omit [FiniteDimensional (LocalField v) L] in
theorem swan_dyadic_term (W : WeierstrassCurve F) (hv : residueCharacteristic v = 2)
    (hW : W.Δ ≠ 0) (i : ℕ) (hi : 0 < i) :
    localSwanTerm v W i = if ∃ σ ∈ localLowerGroup v (localDivisionField v W) i, σ ≠ 1
      then 2 * Nat.card (localLowerGroup v (localDivisionField v W) i) else 0 := by
  split
  · rename_i h
    rw [localSwanTerm,swan_dyadic_no_fixed v W hv hW i hi h,Nat.log_one_right,Nat.sub_zero,mul_comm]
  · rename_i h
    push Not at h
    exact local_swan_zero_at v W hW i h

end SelmerRank.HigherRecord
