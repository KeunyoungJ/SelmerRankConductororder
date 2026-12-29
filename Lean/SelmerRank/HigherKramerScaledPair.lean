import SelmerRank.HigherKramerRamifiedSplit
import SelmerRank.HigherKramerTwistIndex

/-! When the three rational roots have one close pair after
scaling, the ramified norm calculation is a unit calculation. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerScaledPairChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_scaled_pair (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r s t b : F) (hr : shortRhs W r = 0) (hs : shortRhs W s = 0)
    (ht : shortRhs W t = 0) (hf : s ≠ t) (h₁ : w (r-s) = w b) (h₂ : w (r-t) = w b)
    (h₃ : w (s-t) < w b) (hb : b = 1 ∨ b = (finiteUnitsMap v d).val) :
    quadraticNormDimension (finiteUnitsMap v d) h W =
      if ∃ z : F, z^2 = -(3*(r/b)/2) then 1 else 2 := by
  let a := finiteUnitsMap v d
  let V := localShort (W.a₄ / b^2) (W.a₆ / b^3)
  have hb' : b ≠ 0 := hb.elim (fun e => e ▸ one_ne_zero) (fun e => e ▸ a.ne_zero)
  have hc : r ≠ s := sub_ne_zero.mp ((w).ne_zero_iff.mp (h₁.trans_ne ((w).ne_zero_iff.mpr hb')))
  have hd : r ≠ t := sub_ne_zero.mp ((w).ne_zero_iff.mp (h₂.trans_ne ((w).ne_zero_iff.mpr hb')))
  have hk (x y : F) (hx : shortRhs W x = 0) (hy : shortRhs W y = 0) (hn : x ≠ y) :
      x^2+x*y+y^2+W.a₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_zero]
    unfold shortRhs at hx hy
    linear_combination hx-hy
  have hsum : r+s+t = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hf)
    rw [mul_zero]
    linear_combination hk r s hr hs hc - hk r t hr ht hd
  have hΔ : W.Δ = b^6 * V.Δ := by
    simp [localShort,V,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    field_simp
  have hV : V.Δ ≠ 0 := fun e => W.Δ'.ne_zero (by change W.Δ = 0; rw [hΔ,e,mul_zero])
  let : V.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : V.IsElliptic := V.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hV)
  have hV' : quadraticNormDimension a h W = quadraticNormDimension a h V := by
    rcases hb with hb|hb
    · have he' : V = W := by
        ext1
        · exact W.a₁_of_isShortNF.symm
        · exact W.a₂_of_isShortNF.symm
        · exact W.a₃_of_isShortNF.symm
        · simp [V,localShort,hb]
        · simp [V,localShort,hb]
      rw [he']
    · have hW : localShortTwist V.a₄ V.a₆ a = W := by
        ext1
        · exact W.a₁_of_isShortNF.symm
        · exact W.a₂_of_isShortNF.symm
        · exact W.a₃_of_isShortNF.symm
        · change a.val^2*(W.a₄/b^2) = W.a₄
          rw [hb,mul_div_cancel₀ _ (pow_ne_zero _ a.ne_zero)]
        · change a.val^3*(W.a₆/b^3) = W.a₆
          rw [hb,mul_div_cancel₀ _ (pow_ne_zero _ a.ne_zero)]
      have hi := kramer_twist_index v hv a h V.a₄ V.a₆ hV (hW.symm ▸ W.Δ'.ne_zero)
      rw [hW] at hi
      exact hi.symm
  have hr' : shortRhs V (r/b) = 0 := by
    change (r/b)^3+(W.a₄/b^2)*(r/b)+W.a₆/b^3 = 0
    field_simp
    unfold shortRhs at hr
    linear_combination hr
  have hC : 3*(r/b)^2+V.a₄ = ((r-s)/b)*((r-t)/b) := by
    change 3*(r/b)^2+W.a₄/b^2 = _
    field_simp
    linear_combination hk r s hr hs hc + (r-s)*hsum
  have hD : ((s-t)/b)^2 = -3*(r/b)^2-4*V.a₄ := by
    change _ = -3*(r/b)^2-4*(W.a₄/b^2)
    field_simp
    linear_combination 4*hk r s hr hs hc + (t-r-3*s)*hsum
  have hw := (w).ne_zero_iff.mpr hb'
  rw [hV']
  apply kramer_ramified_split v hv d he h V _ hr' _ _ _ hD
  · rw [hC,map_mul,map_div₀,map_div₀,h₁,h₂,div_self hw,one_mul]
  · rw [←hD,map_pow,map_div₀]
    exact pow_lt_one₀ zero_le (by rw [div_lt_iff₀ (zero_lt_iff.mpr hw),one_mul]; exact h₃) (by decide)

end SelmerRank.HigherRecord

