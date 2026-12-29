import SelmerRank.HigherKramerOddDerivative
import SelmerRank.HigherKramerPairResidual

/-! In the remaining additive case an odd derivative order gives
the required odd norm parity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def TamePairResidual (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      ordPrime K v a = 0 → 5 ≤ residueCharacteristic v →
      localConductorExponent v hC (localEquation v p) ≠ 0 →
      ∀ r : LocalField v, r^3+(p.1:LocalField v)*r+(p.2:LocalField v) = 0 →
      (localValuation v (p.1:LocalField v) = 1 ∨
        (¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:LocalField v)) ∧
          (2:ℤ) ∣ completionOrder v (3*r^2+(p.1:LocalField v)))) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
          (completionOrder v (localEquation v p).Δ : ZMod 2)

theorem kramer_odd_pair (hC : LocalConductorInput K) (H : TamePairResidual hC) :
    TameRootResidual hC := by
  intro v p a
  let F := LocalField v
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd hp he hv hc r hr hs
  by_cases hA : localValuation v (p.1:F) = 1
  · exact H v p a h hd hp he hv hc r hr (Or.inl hA)
  have hD := hs.resolve_left hA
  by_cases h₁ : (2:ℤ) ∣ completionOrder v (3*r^2+(p.1:F))
  · exact H v p a h hd hp he hv hc r hr (Or.inr ⟨hD,h₁⟩)
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  have hv' := kramer_tame_six v hv
  have h₂ := kramer_odd_derivative v hv' a he h W hd r hr hD h₁
  change quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) = 1 at h₂
  have hf : localForm v p ≠ 0 := by
    intro he'
    rw [localEquation_disc,localDiscriminant,he',mul_zero] at hd
    exact hd rfl
  have hF : localForm v p ∈ localResidueIdeal v 1 := by
    by_contra hz
    rw [localConductor_tame_primitive hC v p hv' hp hf,ite_eq_right hz] at hc
    exact hc rfl
  have ha : p.1 ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one]
    exact (Valuation.mem_maximalIdeal_iff (v:=localValuation v)).mpr (lt_of_le_of_ne p.1.property hA)
  let c := 3*r^2+(p.1:F)
  let D := -3*r^2-4*(p.1:F)
  have h₃ : (localEquation v p).Δ = (4*c)^2*D := by
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold c D
    ring
  have hz := mul_ne_zero_iff.mp (h₃.symm ▸ hd)
  have h₄ : (completionOrder v (localEquation v p).Δ : ZMod 2) = 1 := by
    have hD' : (completionOrder v D : ZMod 2) = 1 := by
      have hz' : (completionOrder v D : ZMod 2) ≠ 0 :=
        fun he' => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he')
      exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hz'
    rw [completionOrder,h₃,map_mul,WithZero.log_mul ((localValuation v).ne_zero_iff.mpr hz.1)
      ((localValuation v).ne_zero_iff.mpr hz.2),map_pow,WithZero.log_pow,nsmul_eq_mul,
      neg_add,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,
      show (2:ZMod 2) = 0 by decide,zero_mul,neg_zero,zero_add]
    exact hD'
  rw [h₂,localConductor_tame_primitive hC v p hv' hp hf,ite_eq_left hF,ite_eq_left ha,h₄]
  decide

end SelmerRank.HigherRecord

