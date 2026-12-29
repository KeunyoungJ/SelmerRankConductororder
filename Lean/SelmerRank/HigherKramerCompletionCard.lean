import SelmerRank.HigherKramerCompletion
import SelmerRank.HigherKramerCard
import SelmerRank.QuarticLowDiscSolubility

/-! The doubling quotient over a nonsplit tame quadratic field has
the cardinality of the rational two-torsion over that field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField NumberField.LiesOver
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem kramer_division_equiv {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (e : P ≃+ Q) :
    Nat.card (DivisionQuotient P 2) = Nat.card {x : P // 2 • x = 0} ↔
      Nat.card (DivisionQuotient Q 2) = Nat.card {x : Q // 2 • x = 0} := by
  have he : Nat.card {x : P // 2 • x = 0} = Nat.card {x : Q // 2 • x = 0} := by
    refine Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
    intro x
    change 2 • x = 0 ↔ 2 • e x = 0
    rw [←map_nsmul,map_eq_zero_iff _ e.injective]
  rw [he,←AddSubgroup.index_eq_card,←AddSubgroup.index_eq_card,
    ←AddSubgroup.index_map_equiv _ e,AddEquiv.map_range_nsmulAddMonoidHom]

theorem kramer_completion_card (hv : (6:𝓞 K) ∉ v.asIdeal)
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
  have hw' : (6:𝓞 E) ∉ w.asIdeal := by
    intro he
    apply hv
    rw [hw.over]
    change algebraMap (𝓞 K) (𝓞 E) 6 ∈ w.asIdeal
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
  rw [Nat.cast_ofNat,local_order_two_eq_zero w hw',pow_zero,mul_one] at hc
  exact (kramer_division_equiv f).mpr hc

end SelmerRank.HigherRecord

