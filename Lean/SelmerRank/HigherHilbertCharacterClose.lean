import SelmerRank.HigherHilbertPrincipal
import SelmerRank.HigherHilbertTriple

/-! Transfer of local character values to common approximation targets. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "r" => quadraticRoot d h
local notation "i" => algebraMap K L

open CubicDivisor CubicIdealSeries
local notation "R" => ramified K L

variable (P : ∀ w : ↥(ramified K (QuadraticField d h)), QuadraticPlace d h σ w)
local notation "o" => fun w : R => QuadraticPlace.order (P w)
local notation "s" => fun w : R => QuadraticPlace.action (P w)
local notation "B" => quadraticDivisor R o

local notation "t" => ramifiedAction d h σ hσ P
local notation "N" => quadraticProduct t
local notation "D" => quadraticDifference t

local notation "j" => ramifiedBase d h σ hσ P
local notation "J" => ramifiedNorms d h σ hσ P

variable (χ : ((quadraticDifference (ramifiedAction d h σ hσ P)).ker ×
      (quadraticSigns d h → Multiplicative (ZMod 2))) →* Multiplicative (ZMod 2))
    (hχ : ∀ x, χ x = 1 ↔ x ∈ ramifiedNorms d h σ hσ P)


variable (S : Finset (FinitePrime K)) (m : S → ℕ)
    (hm : ∀ v, 3*localNatOrder v.val (2:LocalIntegers v.val)+1 ≤ m v)

include hσ hχ hm in
theorem finite_part_close (v : S) (a b : Kˣ)
    (ha : localValuation v.val ((finiteUnitsMap v.val b).val / (finiteUnitsMap v.val a).val - 1) ≤
      residueThreshold (m v)) :
    finitePartCharacter d h σ hσ P χ v.val b = finitePartCharacter d h σ hσ P χ v.val a := by
  rcases finite_part_choice d h σ hσ P χ hχ v.val with he|he
  · rw [he,he]
  apply Multiplicative.toAdd.injective
  rw [he,he]
  exact normBit_close v.val _ _ _ (hilbert_finite_index_dvd v.val d)
    (ha.trans (residueThreshold_antitone (by specialize hm v; omega)))

include hσ in
theorem arch_part_close (w : InfinitePlace K) (a b : Kˣ)
    (ha : ∀ hr : w.IsReal, (w.embedding_of_isReal hr b.val < 0 ↔ w.embedding_of_isReal hr a.val < 0)) :
    archPartCharacter d h σ hσ P χ w b = archPartCharacter d h σ hσ P χ w a := by
  rcases arch_part_choice d h σ hσ P χ w with he|he
  · rw [he,he]
  apply Multiplicative.toAdd.injective
  rw [he,he]
  by_cases hr : w.IsReal
  · rw [archHilbertBit_real w hr,archHilbertBit_real w hr]
    simp only [ha hr]
  · rw [archHilbertBit_complex w (not_isReal_iff_isComplex.mp hr),
      archHilbertBit_complex w (not_isReal_iff_isComplex.mp hr)]

include hσ hχ hm in
theorem finite_part_single (v : S) (a b : Kˣ)
    (hb : ∀ u : S, localValuation u.val ((finiteUnitsMap u.val b).val /
      (if u.val = v.val then finiteUnitsMap u.val a else 1).val - 1) ≤ residueThreshold (m u))
    (hp : ∀ w : RealPlaces K, ¬ w.val.embedding_of_isReal w.property b.val < 0) :
     (∏ u ∈ S, finitePartCharacter d h σ hσ P χ u b) *
      (∏ w, archPartCharacter d h σ hσ P χ w b) = finitePartCharacter d h σ hσ P χ v.val a := by
  have ha (w : InfinitePlace K) : archPartCharacter d h σ hσ P χ w b = 1 := by
    rw [arch_part_close d h σ hσ P χ w 1 b]
    · exact map_one _
    intro hr
    have he := hp ⟨w,hr⟩
    simp [he]
  rw [Finset.prod_eq_one (fun w _ => ha w),mul_one,Finset.prod_eq_single_of_mem v.val v.property]
  · exact finite_part_close d h σ hσ P χ hχ S m hm v a b (by simpa using hb v)
  · intro u hu he
    rw [finite_part_close d h σ hσ P χ hχ S m hm ⟨u,hu⟩ 1 b (by
      simpa [he,show (⟨u,hu⟩ : S) ≠ v from fun h => he (congrArg Subtype.val h)] using hb ⟨u,hu⟩),map_one]


include hσ hχ hm in
theorem arch_part_single (w : InfinitePlace K) (a b : Kˣ)
    (hb : ∀ u : S, localValuation u.val ((finiteUnitsMap u.val b).val-1) ≤ residueThreshold (m u))
    (hp : ∀ v : RealPlaces K, v.val.embedding_of_isReal v.property b.val < 0 ↔
      v.val = w ∧ v.val.embedding_of_isReal v.property a.val < 0) :
    (∏ u ∈ S, finitePartCharacter d h σ hσ P χ u b) *
      (∏ v, archPartCharacter d h σ hσ P χ v b) = archPartCharacter d h σ hσ P χ w a := by
  have hf (u : FinitePrime K) (hu : u ∈ S) : finitePartCharacter d h σ hσ P χ u b = 1 := by
    rw [finite_part_close d h σ hσ P χ hχ S m hm ⟨u,hu⟩ 1 b (by simpa using hb ⟨u,hu⟩),map_one]
  rw [Finset.prod_eq_one hf,one_mul,Finset.prod_eq_single_of_mem w (Finset.mem_univ _)]
  · apply arch_part_close d h σ hσ P χ w a b
    intro hr
    exact (hp ⟨w,hr⟩).trans (and_iff_right rfl)
  · intro v _ he
    rw [arch_part_close d h σ hσ P χ v 1 b, map_one]
    intro hr
    exact (hp ⟨v,hr⟩).trans (by simp [he])

end SelmerRank.HigherRecord

