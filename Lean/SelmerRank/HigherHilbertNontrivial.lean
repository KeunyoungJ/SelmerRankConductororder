import SelmerRank.HigherHilbertLocalPair
import SelmerRank.LocalRootTests

/-! Nontriviality of the local norm character on global elements. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem finite_nonsplit_index (d : Kˣ) (h : squareClass (finiteUnitsMap v d) ≠ 1) :
    (quadraticNorms (finiteUnitsMap v d)).index = 2 := by
  apply hilbert_nonsplit_index
  intro r hr
  have hn : r ≠ 0 := fun hz => (finiteUnitsMap v d).ne_zero (by rw [←hr,hz]; simp)
  exact h ((square_class_one _).mpr ⟨Units.mk0 r hn,Units.ext hr⟩)

theorem local_bit_approx (d : Kˣ) (b : Fˣ) :
    ∃ a : Kˣ, finiteHilbertBit v d a = normBit (finiteUnitsMap v d) b := by
  let n := 2 * localNatOrder v (2:LocalIntegers v) + 1
  have ho : IsOpen {x : F | localValuation v (x/b.val-1) ≤ residueThreshold n} :=
    (localValuation_ball_open v n 1).preimage (continuous_id.div_const b.val)
  have hb : b.val ∈ {x : F | localValuation v (x/b.val-1) ≤ residueThreshold n} := by
    simp [b.ne_zero]
  obtain ⟨a,ha⟩ := (v.denseRange_algebraMap K).exists_mem_open ho ⟨b.val,hb⟩
  change localValuation v (algebraMap K F a / b.val-1) ≤ residueThreshold n at ha
  have hn : a ≠ 0 := by
    intro he
    rw [he,map_zero,zero_div,zero_sub,(localValuation v).map_neg,map_one] at ha
    exact (residueThreshold_lt_one (show 0 < n by omega)).not_ge ha
  exact ⟨Units.mk0 a hn,normBit_close v _ b _ (hilbert_finite_index_dvd v d) ha⟩

theorem finite_nonsplit_bit (d : Kˣ) (h : squareClass (finiteUnitsMap v d) ≠ 1) :
    ∃ a : Kˣ, finiteHilbertBit v d a = 1 := by
  let N := quadraticNorms (finiteUnitsMap v d)
  have hn : N ≠ ⊤ := by
    intro he
    have hi := finite_nonsplit_index v d h
    rw [show quadraticNorms (finiteUnitsMap v d) = ⊤ from he,Subgroup.index_top] at hi
    norm_num at hi
  obtain ⟨b,hb⟩ : ∃ b : Fˣ, b ∉ N := by
    by_contra! he
    exact hn (eq_top_iff.mpr fun b _ => he b)
  obtain ⟨a,ha⟩ := local_bit_approx v d b
  refine ⟨a,ha.trans ?_⟩
  rw [normBit,ite_eq_right hb]

end SelmerRank.HigherRecord
