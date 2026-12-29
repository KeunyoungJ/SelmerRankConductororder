import SelmerRank.HigherKramerOddPairIndex
import SelmerRank.HigherKramerRootHalf
import SelmerRank.HigherKramerOddTwo

/-! A tangent factor must have odd order at a separated rational two-torsion point of odd distance order. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenTangentChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_tangent (hv : (2:LocalResidue v) ≠ 0)
    (a : Fˣ) (h : ∀ z : F, z^2 ≠ a.val) (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (t : F) (ht : t ≠ 0)
    (he : -3*r^2-4*W.a₄ = a.val*t^2)
    (hc : w (3*r^2+W.a₄) = max (w (3*r)^2) (w (-3*r^2-4*W.a₄)))
    (hd : (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄))
    (ho : ¬ (4:ℤ) ∣ completionOrder v (3*r^2+W.a₄)) :
    quadraticNormDimension a h W = 0 := by
  have hr' : W.toAffine.Nonsingular r 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using hr.symm
  apply kramer_odd_pair_index v hv a h W r hr hr' t ht he
  intro P hP
  obtain ⟨u,m,hu,hu',hm⟩ := kramer_half_root W r hr hr' P hP
  have hh : (3*r+2*u)*(3*r-2*u) = -3*r^2-4*W.a₄ := by linear_combination -4*hu'
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (hh.symm ▸ (he.trans_ne (mul_ne_zero a.ne_zero (pow_ne_zero _ ht))))
  have hx : w (3*r) ≤ w u := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
    rw [←map_pow (w) u,hu',hc]
    exact le_max_left _ _
  have hz : w (3*r+2*u) ≤ w u := by
    apply ((w).map_add _ _).trans
    rw [map_mul (w) 2,kramer_odd_v2 v hv,one_mul]
    exact max_le hx le_rfl
  have h₄ : w (3*r+2*u) = w u := by
    by_contra e
    have hy : w (3*r+2*u) < w u := lt_of_le_of_ne hz e
    have hn : w (3*r-2*u) = w u := by
      rw [show 3*r-2*u = (3*r+2*u)-4*u by ring,sub_eq_add_neg,
        (w).map_add_eq_of_lt_right (by rw [(w).map_neg,map_mul,kramer_odd_v4 v hv,one_mul]; exact hy),
        (w).map_neg,map_mul,kramer_odd_v4 v hv,one_mul]
    apply ho
    rw [completionOrder,←hh,map_mul,WithZero.log_mul ((w).ne_zero_iff.mpr h₁)
      ((w).ne_zero_iff.mpr h₂),hn,←hm,map_pow,WithZero.log_pow,nsmul_eq_mul] at hd
    rw [completionOrder,←hu',map_pow,WithZero.log_pow,nsmul_eq_mul]
    omega
  rw [←hm,map_pow] at h₄
  apply ho
  rw [completionOrder,←hu',map_pow,←h₄,WithZero.log_pow,WithZero.log_pow,nsmul_eq_mul,nsmul_eq_mul]
  omega

end SelmerRank.HigherRecord
