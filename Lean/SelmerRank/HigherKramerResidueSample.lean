import SelmerRank.HigherKramerFiniteNorm

/-! On the nodal reduction choose a smooth point over the quadratic
residue field with a nonsquare distance to the node after taking trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k l : Type} [Field k] [Field l] [Fintype k] [Fintype l] [Algebra k l]
local notation "i" => algebraMap k l

omit [Fintype k] in
theorem kramer_finite_fixed (hf : Module.finrank k l = 2)
    (τ : l ≃ₐ[k] l) (hτ : τ ≠ 1) (x : l) (hx : τ x = x) :
    ∃ y : k, i y = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F:=k) x).mpr
  have he : (Finset.univ : Finset (l ≃ₐ[k] l)) = {1,τ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hf,Finset.card_pair hτ.symm]
  intro s
  have hs : s ∈ ({1,τ} : Finset (l ≃ₐ[k] l)) := he ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hs with rfl|h'
  · rfl
  rw [Finset.mem_singleton.mp h']
  exact hx

theorem kramer_residue_sample (hf : Module.finrank k l = 2)
    (hk : ringChar k ≠ 2) (hl : ringChar l ≠ 2) (h₂ : (2:l) ≠ 0)
    (τ : l ≃ₐ[k] l) (hτ : τ ≠ 1) (b : k) (hb : b ≠ 0)
    (s : l) (hs : s^2 = i b) :
    ∃ t : l, t^2 ≠ (τ t)^2 ∧ t*(t^2-i b) ≠ 0 ∧
      ∀ y : k, i y = (t^2-i b)*((τ t)^2-i b)/(t+τ t)^2 → ¬ IsSquare y := by
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=l) hl
  have hz₁ : 1-z ≠ 0 := fun e => hz ⟨1,by rw [←sub_eq_zero.mp e,one_mul]⟩
  have hz₂ : 1+z ≠ 0 := by
    intro e
    have h₁ : z = -1 := by linear_combination e
    have h₃ : IsSquare (-1:l) := by
      have h₄ : IsSquare (-1:k) ∨ ¬ IsSquare (-1:k) := Classical.em _
      rcases h₄ with h₄|h₄
      · simpa using h₄.map i
      have h₅ : (-1:l) ^ (Fintype.card l/2) = 1 := by
        rw [Module.card_eq_pow_finrank (K:=k) (V:=l),hf]
        obtain ⟨n,hn⟩ : ∃ n, Fintype.card k = 2*n+1 := by
          exact ⟨Fintype.card k/2,by have h' := FiniteField.odd_card_of_char_ne_two hk; omega⟩
        rw [hn,show (2*n+1)^2 / 2 = 2*(n^2+n) by
          apply Nat.div_eq_of_lt_le <;> nlinarith,pow_mul,neg_sq,one_pow,one_pow]
      exact (FiniteField.isSquare_iff hl (neg_ne_zero.mpr one_ne_zero)).mpr h₅
    exact hz (h₁.symm ▸ h₃)
  have hs₀ : s ≠ 0 := fun e => (map_ne_zero i).mpr hb (by rw [←hs,e]; simp)
  let t := s*(1+z)/(1-z)
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero hs₀ hz₂) hz₁
  have hu : ¬ IsSquare (t^2-i b) := by
    rintro ⟨q,hq⟩
    apply hz
    refine ⟨q*(1-z)/(2*s),?_⟩
    rw [←sq,div_pow,mul_pow,pow_two q,←hq,←hs,show t = s*(1+z)/(1-z) from rfl]
    field_simp
    ring
  have hu₀ : t^2-i b ≠ 0 := fun e => hu ⟨0,by rw [e,mul_zero]⟩
  have hne : t^2 ≠ (τ t)^2 := by
    intro he
    have h₁ : τ (t^2-i b) = t^2-i b := by rw [map_sub,map_pow,τ.commutes,he]
    obtain ⟨u,hu'⟩ := kramer_finite_fixed hf τ hτ _ h₁
    apply kramer_finite_square hf hk hl τ hτ _ hu (u^2) (by rw [map_pow,hu',h₁,pow_two])
    exact ⟨u,pow_two _⟩
  have h₁ : τ (τ t) = t := by
    rw [kramer_finite_conjugate hf τ hτ,kramer_finite_conjugate hf τ hτ,
      ←pow_mul,←pow_two,←show Fintype.card l = Fintype.card k ^ 2 from
        (Module.card_eq_pow_finrank (K:=k) (V:=l)).trans (by rw [hf])]
    exact FiniteField.pow_card t
  have h₂' : t+τ t ≠ 0 := fun e => hne (by rw [show τ t = -t by linear_combination e,neg_sq])
  obtain ⟨u,hu'⟩ := kramer_finite_fixed hf τ hτ (t+τ t) (by rw [map_add,h₁,add_comm])
  refine ⟨t,hne,mul_ne_zero ht hu₀,?_⟩
  intro y hy
  have hp := kramer_finite_square hf hk hl τ hτ _ hu (y*u^2) (by
    rw [map_mul,map_pow,hy,hu',div_mul_cancel₀ _ (pow_ne_zero _ h₂'),map_sub,map_pow,τ.commutes])
  exact fun he => hp (he.mul ⟨u,pow_two _⟩)

end SelmerRank.HigherRecord

