import SelmerRank.HigherKramerRamifiedGoodTwist

/-! A primitive equation with coefficient orders at least two
and three and discriminant order six comes from a good model. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerGoodDescentChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_good_descent (d : Kˣ) (he : ordPrime K v d = 1) (p : A × A)
    (h₁ : p.1 ∈ localResidueIdeal v 2) (h₂ : p.2 ∈ localResidueIdeal v 3)
    (hd : w (localEquation v p).Δ = residueThreshold 6) :
    ∃ q : A × A, w (localEquation v q).Δ = 1 ∧ localTwistEquation v d q = localEquation v p := by
  let a := finiteUnitsMap v d
  have ha : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  have hi (x : A) (n : ℕ) (hx : x ∈ localResidueIdeal v n) :
      ∃ y : A, a.val^n * (y:F) = x.val := by
    have hu : w (x.val/a.val^n) ≤ 1 := by
      rw [map_div₀,map_pow,ha,div_le_iff₀ (pow_pos (zero_lt_iff.mpr WithZero.exp_ne_zero) _),one_mul,
        ←WithZero.exp_nsmul,nsmul_eq_mul,mul_neg,mul_one]
      exact (mem_localResidueIdeal v n x).mp hx
    exact ⟨⟨_,hu⟩,mul_div_cancel₀ _ (pow_ne_zero _ a.ne_zero)⟩
  obtain ⟨x,hx⟩ := hi _ _ h₁
  obtain ⟨y,hy⟩ := hi _ _ h₂
  let q := (x,y)
  have hq : localTwistEquation v d q = localEquation v p := by
    ext1
    · rfl
    · rfl
    · rfl
    · exact hx
    · exact hy
  have hΔ : (localTwistEquation v d q).Δ = a.val^6 * (localEquation v q).Δ := by
    simp [localTwistEquation,localEquation,finiteUnitsMap,a,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  refine ⟨q,?_,hq⟩
  rw [←hq,hΔ,map_mul,map_pow,ha,←WithZero.exp_nsmul,nsmul_eq_mul] at hd
  apply mul_left_cancel₀ WithZero.exp_ne_zero
  rw [mul_one,hd]
  rfl

end SelmerRank.HigherRecord

