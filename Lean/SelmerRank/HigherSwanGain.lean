import SelmerRank.HigherSwanFiltration

/-! The gain in ideal depth under a higher ramification automorphism
and its leading term on a power of a uniformizer. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace SelmerRank.HigherRecord
variable {A : Type} [CommRing A] (J : Ideal A) (σ : A →+* A)

theorem lower_group_gain {m : ℕ} (h : ∀ x, σ x - x ∈ J^(m+1))
    (r : ℕ) (x : A) (hx : x ∈ J^r) : σ x - x ∈ J^(m+r) := by
  induction r generalizing x with
  | zero => exact Ideal.pow_le_pow_right (Nat.le_succ m) (h x)
  | succ r ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul,show σ a * σ b - a * b = (σ a-a)*b + a*(σ b-b) + (σ a-a)*(σ b-b) by ring]
      apply Ideal.add_mem
      · apply Ideal.add_mem
        · rw [←add_assoc,pow_succ]
          exact Ideal.mul_mem_mul (ih a ha) hb
        · rw [show m+(r+1) = r+(m+1) by omega,pow_add]
          exact Ideal.mul_mem_mul ha (h b)
      · rw [←add_assoc,pow_succ]
        exact Ideal.mul_mem_mul (ih a ha) (Ideal.pow_le_self (Nat.succ_ne_zero m) (h b))
    · intro a b ha hb
      rw [map_add,add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

theorem lower_power_term {m : ℕ} (hm : 0 < m) (u : A) (hu : u ∈ J^m) (r : ℕ) :
    (1+u)^r - 1 - r*u ∈ J^(m+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (1+u),Nat.cast_succ,show (1+u)^r*(1+u)-1-((r:A)+1)*u =
      ((1+u)^r-1-r*u)*(1+u)+r*(u*u) by ring]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_right _ _ ih
    · apply Ideal.mul_mem_left
      exact Ideal.pow_le_pow_right (show m+1 ≤ m+m by omega)
        (by rw [pow_add]; exact Ideal.mul_mem_mul hu hu)

theorem lower_power_leading {m : ℕ} (hm : 0 < m) (h : ∀ x, σ x - x ∈ J^(m+1))
    (π u : A) (hπ : π ∈ J) (hu : u ∈ J^m) (he : σ π = π * (1+u))
    (r : ℕ) (b : A) : σ (π^r*b) - π^r*b - r*u*(π^r*b) ∈ J^(m+r+1) := by
  have hb := h b
  have hp : π^r ∈ J^r := Ideal.pow_mem_pow hπ _
  rw [map_mul,map_pow,he,mul_pow,show π^r*(1+u)^r*σ b-π^r*b-r*u*(π^r*b) =
    π^r*((1+u)^r-1-r*u)*b + π^r*(1+u)^r*(σ b-b) by ring]
  rw [show m+r+1 = r+(m+1) by omega,pow_add]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hp (lower_power_term J hm u hu r)))
    (Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hp) hb)


theorem lower_power_exact [IsDomain A] (π : A)
    (hJ : J = Ideal.span {π}) (r : ℕ) (x : A) (hx : x ∈ J^r) (hx' : x ∉ J^(r+1)) :
    ∃ b : A, x = π^r*b ∧ b ∉ J := by
  rw [hJ,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
  obtain ⟨b,hb⟩ := hx
  refine ⟨b,hb,fun ht => hx' ?_⟩
  rw [hb,pow_succ]
  exact Ideal.mul_mem_mul (by rw [hJ,Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _)) ht

theorem lower_power_nonzero [IsDomain A] (π : A) (hπ : π ≠ 0) (hJ : J = Ideal.span {π})
    (r : ℕ) (b : A) (hb : b ∉ J) : π^r*b ∉ J^(r+1) := by
  intro hx
  rw [hJ,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_succ] at hx
  obtain ⟨z,hz⟩ := hx
  rw [mul_assoc] at hz
  exact hb (by rw [mul_left_cancel₀ (pow_ne_zero r hπ) hz,hJ,Ideal.mem_span_singleton]; exact dvd_mul_right _ _)

theorem lower_power_product [IsDomain A] (π : A) (hπ : π ≠ 0)
    (hJ : J = Ideal.span {π}) (hmax : J.IsPrime)
    (a b : ℕ) (x y : A) (hx : x ∈ J^a) (hx' : x ∉ J^(a+1)) (hy : y ∈ J^b) (hy' : y ∉ J^(b+1)) :
    x*y ∉ J^(a+b+1) := by
  obtain ⟨u,hu,hu'⟩ := lower_power_exact J π hJ a x hx hx'
  obtain ⟨z,hz,hz'⟩ := lower_power_exact J π hJ b y hy hy'
  rw [hu,hz,show π^a*u*(π^b*z) = π^(a+b)*(u*z) by ring]
  exact lower_power_nonzero J π hπ hJ _ _ (fun e => (hmax.mem_or_mem e).elim hu' hz')


theorem lower_jump_parameter [IsDomain A] (π : A) (hπ : π ≠ 0) (hJ : J = Ideal.span {π})
    (m : ℕ) (hx : σ π - π ∈ J^(m+1)) (hx' : σ π - π ∉ J^(m+2)) :
    ∃ u : A, σ π = π*(1+u) ∧ u ∈ J^m ∧ u ∉ J^(m+1) := by
  obtain ⟨b,hb,hb'⟩ := lower_power_exact J π hJ (m+1) _ hx hx'
  refine ⟨π^m*b,?_,?_,lower_power_nonzero J π hπ hJ m b hb'⟩
  · linear_combination hb
  · rw [hJ,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

theorem lower_unit_term (π u : A) (hπ : π ∈ J) (m : ℕ) (hm : 0 < m)
    (h : ∀ x, σ x - x ∈ J^(m+1)) (hu : u ∈ J^m) (he : σ π = π*(1+u))
    (hJ : J = Ideal.span {π}) (r : ℕ) (x : A) (hx : x ∈ J^r) :
    σ x - x - r*u*x ∈ J^(m+r+1) := by
  rw [hJ,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
  obtain ⟨b,rfl⟩ := hx
  exact lower_power_leading J σ hm h π u hπ hu he r b

theorem lower_commuting [IsDomain A] (τ : A →+* A)
    (π : A) (hπ : π ≠ 0) (hJ : J = Ideal.span {π}) (hmax : J.IsPrime)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hσ : ∀ x, σ x - x ∈ J^(a+1)) (hτ : ∀ x, τ x - x ∈ J^(b+1))
    (hσ' : σ π - π ∉ J^(a+2)) (hτ' : τ π - π ∉ J^(b+2))
    (h : σ (τ π) = τ (σ π)) : (b:A) - a ∈ J := by
  have hp : π ∈ J := by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨u,hu,hu₁,hu₂⟩ := lower_jump_parameter J σ π hπ hJ a (hσ π) hσ'
  obtain ⟨z,hz,hz₁,hz₂⟩ := lower_jump_parameter J τ π hπ hJ b (hτ π) hτ'
  have e : (1+u)*(σ z-z) = (1+z)*(τ u-u) := by
    rw [hz,hu,map_mul,map_mul,hu,hz,map_add,map_add,map_one,map_one] at h
    have h₀ := mul_left_cancel₀ hπ (show π*((1+u)*(1+σ z)) = π*((1+z)*(1+τ u)) by simpa only [mul_assoc] using h)
    linear_combination h₀
  have h₁ := lower_unit_term J σ π u hp a ha hσ hu₁ hu hJ b z hz₁
  have h₂ := lower_unit_term J τ π z hp b hb hτ hz₁ hz hJ a u hu₁
  rw [add_comm b a] at h₂
  have h₃ : u*(σ z-z) ∈ J^(a+b+1) := by
    rw [show a+b+1 = 1+(a+b) by omega,pow_add,pow_one]
    exact Ideal.mul_mem_mul (Ideal.pow_le_self ha.ne' hu₁) (lower_group_gain J σ hσ b z hz₁)
  have h₄ : z*(τ u-u) ∈ J^(a+b+1) := by
    rw [show a+b+1 = 1+(b+a) by omega,pow_add,pow_one]
    exact Ideal.mul_mem_mul (Ideal.pow_le_self hb.ne' hz₁) (lower_group_gain J τ hτ a u hu₁)
  have h₅ : ((b:A)-a)*(u*z) ∈ J^(a+b+1) := by
    rw [show ((b:A)-a)*(u*z) = (τ u-u-a*z*u) - (σ z-z-b*u*z) + (z*(τ u-u) - u*(σ z-z)) by linear_combination e]
    exact Ideal.add_mem _ (Ideal.sub_mem _ h₂ h₁) (Ideal.sub_mem _ h₄ h₃)
  by_contra hn
  exact lower_power_product J π hπ hJ hmax 0 (a+b) _ _ (by simp) (by simpa)
    (by rw [pow_add]; exact Ideal.mul_mem_mul hu₁ hz₁)
    (lower_power_product J π hπ hJ hmax a b _ _ hu₁ hu₂ hz₁ hz₂) (by rw [zero_add]; exact h₅)

end SelmerRank.HigherRecord
