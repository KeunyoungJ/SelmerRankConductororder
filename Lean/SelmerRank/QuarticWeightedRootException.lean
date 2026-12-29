import SelmerRank.QuarticRootException
import SelmerRank.QuarticArchSmallWindow
import SelmerRank.QuarticRecordPlaceWeight

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField Set MeasureTheory MulAction
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticAdelicPlaceWeight_mem_Icc (a : IntegralContent K) (f : QuarticLocalModels K) :
    quarticAdelicPlaceWeight a f∈Icc 0 1 := by
  unfold quarticAdelicPlaceWeight
  refine finprod_induction (·∈Icc 0 1) ⟨zero_le_one,le_rfl⟩ (fun x y hx hy=>?_ )
    (fun v=>quarticPlaceWeight_mem_Icc _ _ _)
  exact ⟨mul_nonneg hx.1 hy.1,(mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem quarticArchSmallWindow_weight_le_one (r f : QuarticArchSpace K)
    (hr : ∀ v,(r v).nonsingular) (g : QuarticArchGroup K) :
    quarticArchWindowWeight r f g (quarticArchSmallWindow K)≤1 := by
  rw [quarticArchSmallWindow_weight r f hr]
  let : Finite (stabilizer (QuarticArchGroup K) r) := (quarticArchStabilizer_bound r hr).1
  have hcard : (1:ℝ≥0∞)≤Nat.card (stabilizer (QuarticArchGroup K) r) := by
    exact_mod_cast Nat.card_pos (α:=stabilizer (QuarticArchGroup K) r)
  have hi : (quarticArchSmallWindowOrbit r).indicator (fun _=>(1:ℝ≥0∞)) (g⁻¹ • f)≤1 := by
    by_cases h : g⁻¹ • f∈quarticArchSmallWindowOrbit r <;> simp [h]
  have hcinv : ((Nat.card (stabilizer (QuarticArchGroup K) r):ℝ≥0∞))⁻¹≤1 := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr hcard
  exact (mul_le_mul' hcinv hi).trans_eq (one_mul 1)

theorem quarticWeightedRootExceptionBox_shell (hCohen : CohenQuarticSpecializationInput)
    (q : QuarticAdelicClass K) (R ρ : ℝ) (hR : 2≤R) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ C : ℝ, 0≤C ∧ ∀ (Z : ℝ), 1≤Z →
      ∀ (S : Set (BinaryQuartic K)), S⊆quarticCoefficientBox q (R*Z^(quarticBoxExponent K ρ)) →
      ∀ w : BinaryQuartic K→ℝ≥0∞, (∀ f∈S,w f≤1) →
        (∑' f : {f : S | f.val.projectiveRoots.Nonempty},w f.val.val) ≤
          ENNReal.ofReal (C*Z^(5/6-1/48:ℝ)) := by
  obtain ⟨C,hC,h⟩ := quarticRootExceptionBox_shell hCohen q R ρ hR hρ hsmall
  refine ⟨C,hC,?_⟩
  intro Z hZ S hS w hw
  obtain ⟨hf,hb⟩ := h Z hZ
  let T := quarticRootExceptionBox q (R*Z^(quarticBoxExponent K ρ))
  let S' := {f : S | f.val.projectiveRoots.Nonempty}
  let e (f : S') : T := ⟨f.val.val,hS f.val.property,f.property⟩
  have hi : Function.Injective e := fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun z : T=>z.val) h))
  let : Finite T := hf.to_subtype
  let : Finite S' := Finite.of_injective e hi
  let : Fintype S' := Fintype.ofFinite _
  calc
    _ ≤ ∑' _ : S', (1:ℝ≥0∞) := ENNReal.tsum_le_tsum (fun f=>hw f.val.val f.val.property)
    _ = (Nat.card S' : ℝ≥0∞) := by
      rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Nat.card_eq_fintype_card]
    _ ≤ (Nat.card T : ℝ≥0∞) := by exact_mod_cast Nat.card_le_card_of_injective e hi
    _ ≤ _ := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hb

end SelmerRank
