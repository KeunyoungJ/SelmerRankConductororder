import SelmerRank.CubicActualArchMass
import SelmerRank.CubicActualRecordWeight

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open NumberField MulAction MeasureTheory CubicSiegel
open scoped ENNReal Pointwise

omit [NumberField K] in
theorem cubicArchWindowWeight_le_one (r f : ArchSpace K) [Finite (stabilizer (CubicArchGroup K) r)]
    (g : CubicArchGroup K) (W : Set (CubicArchGroup K)) :
    cubicArchWindowWeight r f g W ≤ 1 := by
  let G := CubicArchGroup K
  let E := {h : G // h ∈ W ∧ f = g • (h • r)}
  let T := stabilizer G r
  by_cases he : Nonempty E
  · let h := he.some
    let φ : E → T := fun x => ⟨h.val⁻¹*x.val,by
      rw [mem_stabilizer_iff,mul_smul]
      have he' : x.val • r = h.val • r :=
        (MulAction.injective g) (x.property.2.symm.trans h.property.2)
      rw [he',inv_smul_smul]⟩
    have hi : Function.Injective φ := fun _ _ h' =>
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h'))
    have hc : (Nat.card E:ℝ≥0∞) ≤ Nat.card T := by exact_mod_cast Nat.card_le_card_of_injective φ hi
    change (Nat.card T:ℝ≥0∞)⁻¹ * (Nat.card E:ℝ≥0∞) ≤ 1
    have ht : (Nat.card T:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=T)).ne'
    exact (mul_le_mul' le_rfl hc).trans_eq (ENNReal.inv_mul_cancel ht (by simp))
  · let : IsEmpty E := not_nonempty_iff.mp he
    change _ * (Nat.card E:ℝ≥0∞) ≤ 1
    simp

theorem cubicArchWindowWeight_support (r : ArchSpace K) (f : TernaryCubic K)
    (g : CubicArchGroup K) (W : Set (CubicArchGroup K))
    (H Z : ℝ) (hr : ∀ v i, ‖(r v).coordinates i‖ ≤ H*Z^(1/(12*(Module.finrank ℚ K:ℝ))))
    (hw : cubicArchWindowWeight r (archEmbed f) g W ≠ 0) :
    WindowSupport W H Z g f := by
  let E := {h : CubicArchGroup K // h ∈ W ∧ archEmbed f = g • (h • r)}
  have he : Nonempty E := by
    by_contra h
    let : IsEmpty E := not_nonempty_iff.mp h
    apply hw
    change _ * (Nat.card E:ℝ≥0∞) = 0
    simp
  exact ⟨he.some.val,he.some.property.1,r,hr,he.some.property.2⟩

/-- The archimedean multiplicity integral for a rational orbit which has a
Weierstrass section at infinity. The domains are the actual normalized ones. -/
theorem cubicArchSectionMass (hO : CubicOrrSiegelCoverInput K)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (a : IntegralContent K) (ha : contentIdeal (cubicNormalizedPair f hd) = (a.val : NFFractionalIdeal K))
    (hs : ∀ v, (cubicAdelicModel f v).HasPoint)
    (A B : ∀ v : InfinitePlace K, v.Completion)
    (u : CubicArchGroup K)
    (hu : u • (fun v => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v))) = archEmbed f)
    (W : Set (CubicArchGroup K)) (hW : MeasurableSet W) (hw : W⁻¹ = W) :
    ∃ F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q),
      (∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, ∑' x : CubicBetaIntegralPoint q f,
        ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q ⟨x.val,x.property.2⟩)) *
          cubicArchWindowWeight (fun v => TernaryCubic.ofCoordinates
            (cubicWeierstrassCoordinates (A v) (B v))) (archEmbed x.val) g W ∂cubicArchHaarMeasure K) =
        cubicArchHaarMeasure K W / (Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f):ℝ≥0∞) := by
  obtain ⟨F,_,_⟩ := cubicNormalizedDomains hO
  let := cubicArchSection_stabilizer_finite A B
  exact ⟨F,cubicActualArchMass hInv f hd a ha hs _ u hu (fun q => (F q).F) W
    (fun q => (F q).domain) hW hw⟩

end SelmerRank
