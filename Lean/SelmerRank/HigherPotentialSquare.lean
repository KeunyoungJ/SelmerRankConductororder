import SelmerRank.HigherPotentialValuation
import SelmerRank.LocalSquareNeighborhood

/-! Perturbing nonzero coefficients in a sufficiently small valuation ball
preserves their square classes and valuations. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem local_potential_square (x : F) (hx : x ≠ 0) :
    ∃ n : ℕ, ∀ y : F, w (y-x) ≤ residueThreshold n →
      w y = w x ∧ ∃ u : F, u ≠ 0 ∧ y = u^2*x := by
  let k := 2*localNatOrder v 2+1
  let m := (-(w x).log).toNat
  have hu : residueThreshold m ≤ w x := by
    rw [residueThreshold,←WithZero.exp_log ((w).ne_zero_iff.mpr hx),WithZero.exp_le_exp]
    unfold m
    omega
  refine ⟨k+m,fun y hy => ?_⟩
  have he : w (y-x) ≤ residueThreshold k * w x :=
    hy.trans (by rw [←residueThreshold_mul]; exact mul_le_mul' le_rfl hu)
  have hy' : w y = w x := by
    have hr : residueThreshold k < 1 := by
      rw [residueThreshold,←WithZero.exp_zero,WithZero.exp_lt_exp]
      unfold k
      omega
    have hw : 0 < w x := (w).pos_iff.mpr hx
    have hh : w (x+(y-x)) = w x := (w).map_add_eq_of_lt_left (he.trans_lt (mul_lt_of_lt_one_left hw hr))
    rw [add_sub_cancel] at hh
    exact hh
  have hp : w (y/x-1) ≤ residueThreshold k := by
    rw [show y/x-1 = (y-x)/x by field_simp,map_div₀,div_le_iff₀ ((w).pos_iff.mpr hx)]
    exact he
  obtain ⟨u,hu'⟩ := square_of_close_one v _ hp
  refine ⟨hy',u,?_,by rw [hu',div_mul_cancel₀ _ hx]⟩
  intro h
  rw [h,zero_pow (by decide),eq_comm,div_eq_zero_iff] at hu'
  exact ((w).ne_zero_iff.mpr hx) (hy'.symm.trans (by rw [hu'.resolve_right hx,map_zero]))


theorem local_potential_near (p : A × A) (hW : (localEquation v p).Δ ≠ 0)
    (h : 1 < w ((localEquation v p).c₄^3/(localEquation v p).Δ)) :
    ∃ n : ℕ, ∀ q, localPairCongruent v n p q →
      1 < w ((localEquation v q).c₄^3/(localEquation v q).Δ) ∧
      ∃ u : F, u ≠ 0 ∧ -(localEquation v q).c₆/(localEquation v q).c₄ =
        u^2 * (-(localEquation v p).c₆/(localEquation v p).c₄) := by
  let W := localEquation v p
  obtain ⟨h₄,h₆,_,_⟩ := local_potential_invariants v W hW h
  obtain ⟨a,ha⟩ := local_potential_square v W.c₄ h₄
  obtain ⟨b,hb⟩ := local_potential_square v W.c₆ h₆
  obtain ⟨c,hc⟩ := local_potential_square v W.Δ hW
  refine ⟨max a (max b c),fun q hq => ?_⟩
  have h₁ : w ((localEquation v q).c₄-W.c₄) ≤ residueThreshold a := by
    have he := (localPairCongruent_mono (le_max_left _ _) (localPairCongruent_symm hq)).1
    have hn : w (-48:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (-48:A)
    rw [show W = localEquation v p from rfl,localEquation_c4,localEquation_c4,←mul_sub,map_mul]
    exact (mul_le_of_le_one_left zero_le hn).trans he
  have h₂ : w ((localEquation v q).c₆-W.c₆) ≤ residueThreshold b := by
    have he := (localPairCongruent_mono (le_trans (le_max_left _ _) (le_max_right _ _))
      (localPairCongruent_symm hq)).2
    have hn : w (-864:F) ≤ 1 := (adicCompletionIntegers.integers K v).map_le_one (-864:A)
    rw [show W = localEquation v p from rfl,localEquation_c6,localEquation_c6,←mul_sub,map_mul]
    exact (mul_le_of_le_one_left zero_le hn).trans he
  have h₃ : w ((localEquation v q).Δ-W.Δ) ≤ residueThreshold c := by
    rw [show W = localEquation v p from rfl,localEquation_disc,localEquation_disc]
    exact localDiscriminant_congruent (localPairCongruent_mono
      (le_trans (le_max_right _ _) (le_max_right _ _)) (localPairCongruent_symm hq))
  obtain ⟨h₁',r,hr,h₄'⟩ := ha _ h₁
  obtain ⟨_,s,hs,h₆'⟩ := hb _ h₂
  refine ⟨?_,s/r,div_ne_zero hs hr,?_⟩
  · rw [map_div₀,map_pow,h₁',(hc _ h₃).1]
    simpa only [map_div₀,map_pow] using h
  · rw [h₄',h₆',show localEquation v p = W from rfl]
    field_simp

end SelmerRank.HigherRecord

