import SelmerRank.HigherKramerIsolatedScale
import SelmerRank.HigherKramerHalfBit
import SelmerRank.HigherKramerRationalSign

/-! The ramified comparison at a separated root is a single sign
condition on the unit distance after scaling. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC)

def TameIsolatedSign : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ) (r b : LocalField v),
    TameRamifiedDatum hC v p a r →
    (b = 1 ∨ b = (finiteUnitsMap v a).val) →
    localValuation v r = localValuation v b →
    localValuation v (-3*r^2-4*(p.1:LocalField v)) < localValuation v b ^ 2 →
    R.bit v (localTwistEquation v a p) + R.bit v (localEquation v p) =
      if ∃ z : LocalField v, z^2 = 3*(r/b)/2 then 1 else 0

theorem kramer_isolated_disc (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (a : Kˣ) (r : LocalField v) (hd : TameRamifiedDatum hC v p a r)
    (D : (LocalField v)ˣ) (he : D.val = -3*r^2-4*(p.1:LocalField v)) :
    normBit (finiteUnitsMap v a) (-1 * localDiscUnit v p) =
      normBit (finiteUnitsMap v a) (-D) := by
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  let C := 3*r^2+(p.1:F)
  have hr : r^3+(p.1:F)*r+(p.2:F) = 0 := hd.2.2.2.2.2.1
  have h₁ : (localEquation v p).Δ = D.val*(4*C)^2 := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr,he]
    unfold C
    ring
  have hn : 4*C ≠ 0 := fun e => hd.1 (by rw [h₁,e,zero_pow (by decide),mul_zero])
  let u := Units.mk0 (4*C) hn
  have h₂ : -1 * localDiscUnit v p = -D*u^2 := by
    rw [localDiscUnit,dite_eq_left hd.1]
    apply Units.ext
    rw [Units.val_mul,Units.val_neg,Units.val_one,neg_mul,one_mul,Units.val_mk0,Units.val_mul,
      Units.val_neg,Units.val_pow_eq_pow_val,neg_mul]
    exact congrArg Neg.neg h₁
  rw [h₂,normBit_mul_square_right _ (hilbert_finite_index_dvd v a)]

theorem kramer_isolated_unit (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (r b : LocalField v) (hb : b ≠ 0) (he : localValuation v r = localValuation v b) :
    localValuation v (-(3*(r/b)/2)) = 1 := by
  let F := LocalField v
  let w := localValuation v
  rw [(w).map_neg,map_div₀,map_mul,map_div₀,he,div_self ((w).ne_zero_iff.mpr hb),
    (localTame_constants v hv).1,←map_ofNat (algebraMap K F) 3,localValuation_algebraMap_exp v
    (by norm_num),(coeffOrder_two_three v hv).2,neg_zero,WithZero.exp_zero,one_mul,div_one]

theorem kramer_isolated_half (hL : TameIsolatedSign R) : TameHalfSign R := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro r h hd h₁ _ hn
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let L := QuadraticField (finiteUnitsMap v a) h
  let i := algebraMap F L
  let D := -3*r^2-4*(p.1:F)
  have hD : ∀ z : F, z^2 ≠ D := fun z hz => hn (i z) (by rw [←map_pow,hz])
  have hC' : ∃ z : F, z^2 = 3*r^2+(p.1:F) := by
    by_contra! he
    exact h₁ ⟨hD,he⟩
  obtain ⟨b,hb,he,hx⟩ := kramer_isolated_scale v p a r hd hD hC'
  have hv := kramer_tame_six v hd.2.2.2.1
  have hB := kramer_isolated_unit v hv r b (hb.elim (fun e => e ▸ one_ne_zero)
    (fun e => e ▸ (finiteUnitsMap v a).ne_zero)) he
  let t := Units.mk0 (2:F) (by norm_num)
  let z := Units.mk0 D (fun e => hD 0 (by rw [e,zero_pow (by decide)]))
  let y := z/t^2
  have hy : y.val = D/4 := by
    rw [show y = z/t^2 from rfl,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
    change D/(2:F)^2 = _
    norm_num
  have hY : ∀ u : L, u^2 ≠ i y.val := by
    intro u hu
    apply hn (u*i 2)
    rw [mul_pow,hu,hy,←map_pow,←map_mul,show (2:F)^2 = 4 by norm_num,div_mul_cancel₀ _ (by norm_num)]
  rw [kramer_pair_criterion v hv a h (localEquation v p) r hd.2.2.2.2.2.1 b hb hB hx hD,
    kramer_isolated_disc v p a r hd z rfl,hL v p a r b hd hb he hx]
  have he' := kramer_half_bit v hv a hd.2.2.1 h _ y hB hY
  rw [show -z = -y*t^2 by unfold y; rw [neg_mul,div_mul_cancel],
    normBit_mul_square_right _ (hilbert_finite_index_dvd v a)]
  rw [hy,neg_neg] at he'
  exact he'

end SelmerRank.HigherRecord

