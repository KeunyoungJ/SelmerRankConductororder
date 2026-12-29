import SelmerRank.HigherKramerCompletionCard
import SelmerRank.HigherKramerCard
import SelmerRank.QuarticLowDiscSolubility

/-! The doubling quotient over a nonsplit odd-place quadratic field has
the cardinality of the rational two-torsion over that field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField NumberField.LiesOver
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem kramer_odd_completion_card (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    let P := (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Point
    Nat.card (DivisionQuotient P 2) = Nat.card {x : P // 2 • x = 0} := by
  have hg (x : K) : x^2 ≠ d.val := by
    intro hx
    exact h (algebraMap K F x) (by rw [←map_pow,hx]; rfl)
  let E := QuadraticField d hg
  let : NumberField E := quadraticNumberField d hg
  obtain ⟨w,hw⟩ := exists_finitePrime_above (L:=E) v
  let := hw
  let := finiteCompletionAlgebra v w
  obtain ⟨e⟩ := kramer_completion v d hg h w
  have h₂ : (2:𝓞 K) ∉ v.asIdeal := by
    intro he
    have ht := (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact hv)
    change localValuation v ((LocalIntegers v).subtype 2) = 1 at ht
    rw [map_ofNat,←map_ofNat (algebraMap K F) 2] at ht
    rw [localValuation_algebraMap] at ht
    exact ((v.valuation_lt_one_iff_mem (K:=K) (r:=2)).mpr he).ne (by simpa only [map_ofNat] using ht)
  have hw' : (2:𝓞 E) ∉ w.asIdeal := by
    intro he
    apply h₂
    rw [hw.over]
    change algebraMap (𝓞 K) (𝓞 E) 2 ∈ w.asIdeal
    rw [map_ofNat]
    exact he
  let g := Affine.Point.map (W':=W.toAffine) e.toAlgHom
  have hs : Function.Surjective g := by
    intro x
    refine ⟨Affine.Point.map e.symm.toAlgHom x,?_⟩
    dsimp [g]
    rw [Affine.Point.map_map]
    cases x with
    | zero => rfl
    | some x y hxy => exact Affine.Point.some.injEq .. |>.mpr ⟨e.apply_symm_apply x,e.apply_symm_apply y⟩
  let f := AddEquiv.ofBijective g ⟨Affine.Point.map_injective _,hs⟩
  obtain ⟨_,hc⟩ := mattuck_division_card w (mattuck_direct E) (W⁄(LocalField w)) 2 (by decide)
  have ht : localNatOrder w 2 = 0 := by
    have h' : localValuation w ((2:LocalIntegers w):LocalField w) = 1 := by
      change localValuation w ((LocalIntegers w).subtype 2) = 1
      rw [map_ofNat,←map_ofNat (algebraMap E (LocalField w)) 2]
      rw [localValuation_algebraMap]
      simpa only [map_ofNat] using (w.valuation_eq_one_iff_notMem (K:=E)).mpr hw'
    simp [localNatOrder,h']
  rw [Nat.cast_ofNat,ht,pow_zero,mul_one] at hc
  exact (kramer_division_equiv f).mpr hc

end SelmerRank.HigherRecord


