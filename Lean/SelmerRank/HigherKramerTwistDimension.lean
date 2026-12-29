import SelmerRank.HigherKramerTwistPoint
import SelmerRank.HigherKramerTwistCard
import SelmerRank.HigherGoodNorm
import SelmerRank.HigherHilbertExtension

/-! For a ramified quadratic twist of a tame good model both
norm images are the corresponding doubling subgroups. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerTwistDimensionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_good_double (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : A × A) (hv : (6:𝓞 K) ∉ v.asIdeal) (hg : w (localEquation v p).Δ = 1)
    (P : ((localEquation v p)⁄(OddQuadraticField v d hodd)).toAffine.Point) :
    ∃ B, ellipticNorm (localEquation v p) P = 2 • B := by
  obtain ⟨r,s,hr,_,hn,hdiv⟩ := good_ramified_direct K v d hodd p hv hg
  obtain ⟨A₀,ha⟩ := hr (s P)
  obtain ⟨B,hb,hB⟩ := hdiv (ellipticNorm (localEquation v p) P - 2 • A₀) (by
    rw [AddMonoidHom.mem_ker,map_sub,hn,map_nsmul,ha,sub_self])
  exact ⟨B+A₀,by rw [smul_add,hB,sub_add_cancel]⟩

theorem kramer_double_card (d : Fˣ) (h : ∀ x : F, x^2 ≠ d.val) (W : WeierstrassCurve F)
    (hn : ∀ P : (W⁄(QuadraticField d h)).toAffine.Point, ∃ B, ellipticNorm W P = 2 • B) :
    Nat.card (quadraticNormQuotient d h W) = Nat.card (DivisionQuotient W.toAffine.Point 2) := by
  have he : (ellipticNorm (L:=QuadraticField d h) W).range =
      (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range := by
    ext x
    constructor
    · rintro ⟨P,rfl⟩
      obtain ⟨B,hB⟩ := hn P
      exact ⟨B,hB.symm⟩
    · rintro ⟨B,rfl⟩
      exact ⟨finiteExtensionPointMap W B,by rw [ellipticNorm_of_base,quadraticField_finrank]; rfl⟩
  unfold quadraticNormQuotient DivisionQuotient
  rw [he]

theorem kramer_twist_dimension (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : A × A) (hv : (6:𝓞 K) ∉ v.asIdeal) (hg : w (localEquation v p).Δ = 1)
    (hd : (localEquation v p).Δ ≠ 0) (ht : (localTwistEquation v d p).Δ ≠ 0) :
    quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd) (localEquation v p) =
      quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd) (localTwistEquation v d p) := by
  let e := finiteUnitsMap v d
  let h : ∀ z : F, z^2 ≠ e.val := odd_order_local_nonsquare v d hodd
  let W := localShort (p.1:F) (p.2:F)
  let V := localShortTwist (p.1:F) (p.2:F) e
  let : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut e h
  have h₁ := kramer_good_double v d hodd p hv hg
  have h₂ := kramer_twist_double e h (p.1:F) (p.2:F) σ hσ h₁
  apply (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
  change 2 ^ quadraticNormDimension e h W = 2 ^ quadraticNormDimension e h V
  rw [←kramer_finite_card v e h W hd,←kramer_finite_card v e h V ht,
    kramer_double_card v e h W h₁,kramer_double_card v e h V h₂]
  exact kramer_twist_division_card v hv _ _ _ hd ht

end SelmerRank.HigherRecord

