import SelmerRank.HigherKramerPairTrace
import SelmerRank.HigherKramerTwistCard
import SelmerRank.HigherKramerUnramifiedNorm

/-! The unique rational two-torsion point in odd residue characteristic
with unramified quadratic splitting generates the doubling quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerOddPairIndexChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_pair_index (hv : (2:LocalResidue v) ≠ 0)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val) (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (hr' : W.toAffine.Nonsingular r 0)
    (t : F) (ht : t ≠ 0) (he : -3*r^2-4*W.a₄ = d.val*t^2)
    (hn : ∀ P : W.toAffine.Point, 2 • P ≠ .some r 0 hr') :
    quadraticNormDimension d h W = 0 := by
  let S := {x : F // x^3+W.a₄*x+W.a₆ = 0}
  have hs (x : S) : x.val = r := by
    by_contra hx
    have h₁ : x.val^2+x.val*r+r^2+W.a₄ = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
      rw [mul_zero]
      exact (show (x.val-r)*(x.val^2+x.val*r+r^2+W.a₄) = 0 by
        have hh := x.property
        unfold shortRhs at hr
        linear_combination hh - hr)
    apply h ((2*x.val+r)/t)
    rw [div_pow,div_eq_iff (pow_ne_zero _ ht),←he]
    linear_combination 4*h₁
  let : Unique S := ⟨⟨⟨r,hr⟩⟩,fun x => Subtype.ext (hs x)⟩
  let P := Affine.Point.some r 0 hr'
  let Q := DivisionQuotient W.toAffine.Point 2
  obtain ⟨hf,hc⟩ := mattuck_division_card v (mattuck_direct K) W 2 (by decide)
  let : Finite Q := hf
  have hcard : Nat.card Q = 2 := by
    have h₀ : localNatOrder v 2 = 0 := by
      have ht : localValuation v ((2:LocalIntegers v):F) = 1 :=
        (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact hv)
      simp [localNatOrder,ht]
    rw [Nat.cast_ofNat,h₀,pow_zero,mul_one] at hc
    simp only [two_nsmul] at hc
    change Nat.card (DivisionQuotient W.toAffine.Point 2) = 2
    have hw : W = ⟨0,0,0,W.a₄,W.a₆⟩ := by
      ext1
      · exact W.a₁_of_isShortNF
      · exact W.a₂_of_isShortNF
      · exact W.a₃_of_isShortNF
      · rfl
      · rfl
    have hn' : W.Δ ≠ 0 := W.Δ'.ne_zero
    rw [hw] at hn'
    rw [hc,hw,kramer_residue_card _ _ (by norm_num) hn']
    change Nat.card (Option S) = 2
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_unique]
  let f : Fin 2 → Q := ![0,QuotientAddGroup.mk P]
  have hi : Function.Injective f := by
    have hp : (QuotientAddGroup.mk P : Q) ≠ 0 := by
      intro he'
      obtain ⟨Y,hY⟩ := (QuotientAddGroup.eq_zero_iff _).mp he'
      exact hn Y hY
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
    · exact (hp hxy.symm).elim
    · exact (hp hxy).elim
  have hsurj := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,by rw [Nat.card_fin,hcard]⟩
  let N := ellipticNorm (L:=QuadraticField d h) W
  have hle : (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range ≤ N.range := by
    rintro _ ⟨Y,rfl⟩
    exact ⟨finiteExtensionPointMap W Y,by unfold N; rw [ellipticNorm_of_base,quadraticField_finrank]; rfl⟩
  apply kramer_norm_zero v d h W
  intro X
  obtain ⟨i,hi'⟩ := hsurj.2 (QuotientAddGroup.mk X)
  fin_cases i
  · change (0:Q) = QuotientAddGroup.mk X at hi'
    exact hle ((QuotientAddGroup.eq_zero_iff _).mp hi'.symm)
  · change (QuotientAddGroup.mk P:Q) = QuotientAddGroup.mk X at hi'
    have hm := hle (QuotientAddGroup.eq_iff_sub_mem.mp hi')
    have hp : P ∈ N.range := kramer_pair_trace d h W r hr hr' t ht he
    have hX := N.range.sub_mem hp hm
    rw [sub_sub_cancel] at hX
    exact hX

end SelmerRank.HigherRecord


