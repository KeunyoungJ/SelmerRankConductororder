import SelmerRank.HigherSwanTorsion

/-! Fixed auxiliary torsion is a subgroup of the full geometric torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "p" => auxiliaryPrime v
local notation "L" => localDivisionField v W

def localFixedSubgroup (i : ℕ) : AddSubgroup (W⁄L).toAffine.Point where
  carrier := localFixedTorsion v W i
  zero_mem' := ⟨nsmul_zero _,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨by rw [nsmul_add,ha,hb,add_zero],fun σ h => by rw [map_add,ha' σ h,hb' σ h]⟩
  neg_mem' := by
    rintro a ⟨ha,ha'⟩
    exact ⟨by change (nsmulAddMonoidHom p) (-a) = 0; rw [map_neg,show (nsmulAddMonoidHom p) a = 0 from ha,neg_zero],fun σ h => by rw [map_neg,ha' σ h]⟩

theorem local_fixed_torsion_size (hW : W.Δ ≠ 0) (i : ℕ) :
    ∃ d : ℕ, d ≤ 2 ∧ Nat.card (localFixedTorsion v W i) = p^d := by
  let B := killedSubgroup (W⁄L).toAffine.Point p
  have hc : Nat.card B = p^2 := local_division_torsion_card v W hW
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (auxiliaryPrime_spec v).1.ne_zero)
  let g : localFixedSubgroup v W i →+ B :=
    ((localFixedSubgroup v W i).subtype).codRestrict _ (fun x => x.property.1)
  have hd := AddSubgroup.card_dvd_of_injective g
    (fun x y h => Subtype.ext (show x.val = y.val from congrArg (fun z : B => z.val) h))
  rw [hc] at hd
  exact (Nat.dvd_prime_pow (auxiliaryPrime_spec v).1).mp hd

theorem local_lower_group_nonempty (i : ℕ) : (localLowerGroup v L i).Nonempty := by
  refine ⟨1,fun x => ⟨0,zero_mem _,?_⟩⟩
  change (0:L) = x.val - x.val
  rw [sub_self]

theorem local_fixed_full (hW : W.Δ ≠ 0) (i : ℕ)
    (hi : ∀ σ ∈ localLowerGroup v L i, σ = 1) :
    Nat.card (localFixedTorsion v W i) = p^2 := by
  have he : localFixedTorsion v W i = {x : (W⁄L).toAffine.Point | p • x = 0} := by
    ext x
    refine ⟨fun hx => hx.1,fun hx => ⟨hx,fun σ hσ => ?_⟩⟩
    rw [hi σ hσ]
    exact Affine.Point.map_id _
  rw [he]
  exact local_division_torsion_card v W hW

end SelmerRank.HigherRecord

