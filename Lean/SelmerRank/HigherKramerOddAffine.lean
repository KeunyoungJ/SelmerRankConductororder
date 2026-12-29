import SelmerRank.HigherKramerFiniteDifference
import SelmerRank.HigherHilbertResidue

/-! A second affine class on the split cubic when the separated
root has nonsquare unit distance to the close pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local notation "A" => LocalIntegers v
local notation "φ" => IsLocalRing.residue A
local instance kramerOddAffineChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_affine (hv : (6:𝓞 K) ∉ v.asIdeal)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r s t : F) (hr : shortRhs W r = 0) (hs : shortRhs W s = 0) (he : r+s+t = 0)
    (hb : w (s-r) = 1) (hu : w (s-t) < 1)
    (hn : ∀ z : F, z^2 ≠ s-r) :
    ∃ x y : F, W.toAffine.Nonsingular x y ∧ w (x-r) = 1 ∧
      (∀ z : F, z^2 ≠ x-r) ∧ ∃ u : F, u ≠ 0 ∧ x-s = u^2*(s-t) := by
  obtain ⟨u,hu₀,hu₁,hu₂,hu₃⟩ := kramer_unit_difference v hv
  let c := s-t
  let x := s+u^2*c
  have h₁ : x-r = s-r+u^2*c := by unfold x; ring
  have h₂ : w (u^2*c) < 1 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu₀)).trans_lt hu
  obtain ⟨hx,m,hm,hm'⟩ := kramer_near_unit v hv _ _ hb h₂
  rw [←h₁] at hx hm'
  have hx' : ∀ z : F, z^2 ≠ x-r := by
    intro z hz
    apply hn (z/m)
    rw [div_pow,hz,hm',mul_div_cancel_right₀ _ (pow_ne_zero _ hm)]
  let a : A := ⟨x-r,hx.le⟩
  let b : A := ⟨u^2+1,hu₂.le⟩
  have ha : φ a ≠ 0 := (localResidue_nonzero_iff_valuation_one v a).mpr hx
  have hb' : φ b ≠ 0 := (localResidue_nonzero_iff_valuation_one v b).mpr hu₂
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  have he' : IsSquare (φ (a*b)) := by
    rw [map_mul]
    rcases hilbert_residue_square_pair _ _ ha hb' with h|h|h
    · obtain ⟨y,hy⟩ := local_residue_square_lift v hv a ha h
      exact (hx' y hy).elim
    · obtain ⟨y,hy⟩ := local_residue_square_lift v hv b hb' h
      exact (hu₃ y hy).elim
    · exact h
  obtain ⟨y,hy⟩ := local_residue_square_lift v hv (a*b) (by rw [map_mul]; exact mul_ne_zero ha hb') he'
  change y^2 = (x-r)*(u^2+1) at hy
  have hsr : s ≠ r := fun e => (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero) (sub_eq_zero.mpr e)
  have hh : s^2+s*r+r^2+W.a₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hsr)
    rw [mul_zero]
    unfold shortRhs at hr hs
    linear_combination hs - hr
  have hf : shortRhs W x = (x-r)*(x-s)*(x-t) := by
    unfold shortRhs at hr ⊢
    linear_combination hr + (x-r)*hh + (x-r)*(x-s)*he
  refine ⟨x,y*u*c,?_,hx,hx',u,hu₁,by unfold x; ring⟩
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
  rw [Affine.equation_iff]
  simp
  change (y*u*c)^2 = shortRhs W x
  rw [hf,mul_pow,mul_pow,hy]
  unfold x c
  ring

end SelmerRank.HigherRecord

