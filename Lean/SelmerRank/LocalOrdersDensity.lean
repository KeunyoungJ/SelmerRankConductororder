import SelmerRank.LocalFiberMass

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def localNatOrder (v : FinitePrime K) (a : LocalIntegers v) : ℕ :=
  (-(localValuation v (a:LocalField v)).log).toNat

theorem localNatOrder_val (v : FinitePrime K) (a : LocalIntegers v) (ha : a ≠ 0) :
    localValuation v (a:LocalField v) = residueThreshold (localNatOrder v a) := by
  have hn : (a:LocalField v) ≠ 0 := fun h => ha (Subtype.ext h)
  have hz := (localValuation v).ne_zero_iff.mpr hn
  have he := WithZero.exp_log hz
  have hh : (localValuation v (a:LocalField v)).log ≤ 0 := by
    rw [← WithZero.exp_le_exp,he,WithZero.exp_zero]
    exact a.property
  unfold residueThreshold localNatOrder
  rw [Int.toNat_of_nonneg (by omega)]
  simp [he]

theorem localResidueIdeal_iff (v : FinitePrime K) (n : ℕ) (a : LocalIntegers v) :
    a ∈ localResidueIdeal v n ↔ a = 0 ∨ n ≤ localNatOrder v a := by
  by_cases h : a = 0
  · simp [h]
  · rw [mem_localResidueIdeal,localNatOrder_val v a h,residueThreshold,residueThreshold,WithZero.exp_le_exp]
    simp [h]

theorem localResidueIdeal_mono (v : FinitePrime K) {n m : ℕ} (h : n ≤ m) :
    localResidueIdeal v m ≤ localResidueIdeal v n := by
  intro x hx
  rw [localResidueIdeal_iff] at hx ⊢
  exact hx.imp id (h.trans ·)

theorem residueThreshold_antitone : Antitone residueThreshold := by
  intro a b hab
  rw [residueThreshold,residueThreshold,WithZero.exp_le_exp]
  omega

theorem residueThreshold_pow (n k : ℕ) :
    residueThreshold n ^ k = residueThreshold (k*n) := by
  rw [residueThreshold,residueThreshold,← WithZero.exp_nsmul,nsmul_eq_mul]
  congr 1
  push_cast
  ring

theorem residueThreshold_mul (a b : ℕ) :
    residueThreshold a * residueThreshold b = residueThreshold (a+b) := by
  rw [residueThreshold,residueThreshold,residueThreshold,← WithZero.exp_add]
  congr 1
  push_cast
  ring

theorem residueThreshold_injective : Function.Injective residueThreshold := by
  intro a b h
  have hh := WithZero.exp_injective h
  omega

theorem localTame_constants (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    localValuation v (2:LocalField v) = 1 ∧
      localValuation v (4:LocalField v) = 1 ∧ localValuation v (27:LocalField v) = 1 := by
  obtain ⟨h2,h3⟩ := coeffOrder_two_three v hv
  have h₂ : localValuation v (2:LocalField v) = 1 := by
    rw [← map_ofNat (algebraMap K (LocalField v)) 2,localValuation_algebraMap_exp v (by norm_num),h2,
      neg_zero,WithZero.exp_zero]
  have h₃ : localValuation v (3:LocalField v) = 1 := by
    rw [← map_ofNat (algebraMap K (LocalField v)) 3,localValuation_algebraMap_exp v (by norm_num),h3,
      neg_zero,WithZero.exp_zero]
  exact ⟨h₂,by rw [show (4:LocalField v) = 2^2 by norm_num,map_pow,h₂,one_pow],
    by rw [show (27:LocalField v) = 3^3 by norm_num,map_pow,h₃,one_pow]⟩

theorem valuation_cancel_terms (v : FinitePrime K) (x y : LocalField v)
    {r : WithZero (Multiplicative ℤ)} (hsum : localValuation v (x+y) ≤ r)
    (hx : r < localValuation v x) :
    localValuation v y = localValuation v x := by
  have h₁ := (localValuation v).map_sub (x+y) y
  have h₂ := (localValuation v).map_sub (x+y) x
  rw [add_sub_cancel_right] at h₁
  rw [add_sub_cancel_left] at h₂
  have hy : localValuation v x ≤ localValuation v y := by
    by_contra! h
    exact (not_lt_of_ge h₁) (max_lt (hsum.trans_lt hx) h)
  exact le_antisymm (h₂.trans (max_le (hsum.trans hx.le) le_rfl)) hy

/-- Either both monomial terms attain the requested depth, or their
nonzero leading valuations coincide strictly below it. -/
theorem tameForm_split (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (p : LocalIntegers v × LocalIntegers v) (m : ℕ)
    (hF : localForm v p ∈ localResidueIdeal v m) :
    (p.1 ∈ localResidueIdeal v ((m+2)/3) ∧ p.2 ∈ localResidueIdeal v ((m+1)/2)) ∨
      (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3*localNatOrder v p.1 = 2*localNatOrder v p.2 ∧
        3*localNatOrder v p.1 < m) := by
  obtain ⟨_,h4,h27⟩ := localTame_constants v hv
  let x := (4:LocalField v)*(p.1:LocalField v)^3
  let y := (27:LocalField v)*(p.2:LocalField v)^2
  let val := localValuation v
  have hs : val (x+y) ≤ residueThreshold m := hF
  have hX : val x = val (p.1:LocalField v)^3 := by dsimp [x,val]; rw [map_mul,h4,one_mul,map_pow]
  have hY : val y = val (p.2:LocalField v)^2 := by dsimp [y,val]; rw [map_mul,h27,one_mul,map_pow]
  by_cases hx : val x ≤ residueThreshold m
  · have hy : val y ≤ residueThreshold m := by
      have hh := val.map_sub (x+y) x
      rw [add_sub_cancel_left] at hh
      exact hh.trans (max_le hs hx)
    left
    constructor
    · rw [localResidueIdeal_iff]
      by_cases ha : p.1 = 0
      · exact Or.inl ha
      · right
        rw [hX,show val (p.1:LocalField v) = residueThreshold (localNatOrder v p.1) from localNatOrder_val v _ ha,
          residueThreshold_pow,residueThreshold,residueThreshold,WithZero.exp_le_exp] at hx
        omega
    · rw [localResidueIdeal_iff]
      by_cases hb : p.2 = 0
      · exact Or.inl hb
      · right
        rw [hY,show val (p.2:LocalField v) = residueThreshold (localNatOrder v p.2) from localNatOrder_val v _ hb,
          residueThreshold_pow,residueThreshold,residueThreshold,WithZero.exp_le_exp] at hy
        omega
  · right
    have he := valuation_cancel_terms v x y hs (lt_of_not_ge hx)
    have ha : p.1 ≠ 0 := by
      intro h
      have hz : val x = 0 := by rw [hX,h]; simp
      exact hx (hz ▸ zero_le)
    have hb : p.2 ≠ 0 := by
      intro h
      have hz : val y = 0 := by rw [hY,h]; simp
      exact hx (he ▸ hz ▸ zero_le)
    refine ⟨ha,hb,?_,?_⟩
    · rw [hX,hY,show val (p.1:LocalField v) = residueThreshold (localNatOrder v p.1) from localNatOrder_val v _ ha,
        show val (p.2:LocalField v) = residueThreshold (localNatOrder v p.2) from localNatOrder_val v _ hb,
        residueThreshold_pow,residueThreshold_pow] at he
      exact residueThreshold_injective he.symm
    · rw [hX,show val (p.1:LocalField v) = residueThreshold (localNatOrder v p.1) from localNatOrder_val v _ ha,
        residueThreshold_pow,residueThreshold,residueThreshold,WithZero.exp_le_exp] at hx
      omega

end SelmerRank
