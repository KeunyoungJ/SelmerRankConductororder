import SelmerRank.PrimitiveModel
import SelmerRank.QuadraticNorm
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

set_option autoImplicit false
noncomputable section
open IsDedekindDomain HeightOneSpectrum Filter
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def finiteUnitsMap (v : FinitePrime K) : Kˣ →* (LocalField v)ˣ :=
  Units.map (algebraMap K (LocalField v))

def archUnitsMap (w : NumberField.InfinitePlace K) : Kˣ →* w.Completionˣ :=
  Units.map (algebraMap K w.Completion)

def finiteHilbertBit (v : FinitePrime K) (d a : Kˣ) : ZMod 2 :=
  normBit (finiteUnitsMap v d) (finiteUnitsMap v a)

def archHilbertBit (w : NumberField.InfinitePlace K) (d a : Kˣ) : ZMod 2 :=
  normBit (archUnitsMap w d) (archUnitsMap w a)

/-- Ramification of the quadratic norm-residue character is its
nontriviality on the local units. -/
def finiteRamified (v : FinitePrime K) (d : Kˣ) : Prop :=
  ∃ a : (LocalField v)ˣ, a ∈ (LocalIntegers v).units ∧
    normBit (finiteUnitsMap v d) a ≠ 0

/-- Standard local and global quadratic norm-residue theorems.
The norm subgroup was defined by its norm equation, including split d.
The odd-place assertion needs only places away from six here. -/
structure HilbertInput (K : Type) [Field K] [NumberField K] : Prop where
  finite_index : ∀ (v : FinitePrime K) (d : Kˣ), (quadraticNorms (finiteUnitsMap v d)).index ∣ 2
  arch_index : ∀ (w : NumberField.InfinitePlace K) (d : Kˣ), (quadraticNorms (archUnitsMap w d)).index ∣ 2
  tame_ramified : ∀ (v : FinitePrime K) (d : Kˣ), (6 : 𝓞 K) ∉ v.asIdeal →
    (finiteRamified v d ↔ ¬ (2:ℤ) ∣ ordPrime K v d)
  reciprocity : ∀ d a : Kˣ,
    (∑ᶠ v : FinitePrime K, finiteHilbertBit v d a) +
      ∑ w : NumberField.InfinitePlace K, archHilbertBit w d a = 0

def ramifiedPlaces (_h : HilbertInput K) (d : Kˣ) : Finset (FinitePrime K) :=
  (wildPlaces K ∪ oddTame d).filter (fun v => finiteRamified v d)

@[simp] theorem mem_ramifiedPlaces (h : HilbertInput K) (d : Kˣ) (v : FinitePrime K) :
    v ∈ ramifiedPlaces h d ↔ finiteRamified v d := by
  simp only [ramifiedPlaces,Finset.mem_filter,Finset.mem_union,mem_wildPlaces,mem_oddTame]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  by_cases hh : (6 : 𝓞 K) ∈ v.asIdeal
  · exact Or.inl hh
  · exact Or.inr ⟨hh,(h.tame_ramified v d hh).mp hv⟩

def globalUniformizer (v : FinitePrime K) : Kˣ :=
  (uniformizer_ord_exists v).choose

theorem globalUniformizer_order (v : FinitePrime K) :
    ordPrime K v (globalUniformizer v) = 1 :=
  (uniformizer_ord_exists v).choose_spec

theorem finiteUnitsMap_mem_units (v : FinitePrime K) (a : Kˣ)
    (ha : ordPrime K v a = 0) :
    finiteUnitsMap v a ∈ (LocalIntegers v).units := by
  rw [adicCompletionIntegers.mem_units_iff_valued_eq_one]
  change localValuation v (algebraMap K (LocalField v) (a:K)) = 1
  rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,ha,neg_zero,WithZero.exp_zero]

theorem finiteHilbert_unramified (h : HilbertInput K) (v : FinitePrime K)
    (d a : Kˣ) (hv : ¬ finiteRamified v d) :
    finiteHilbertBit v d a =
      (ordPrime K v a : ZMod 2) * finiteHilbertBit v d (globalUniformizer v) := by
  let n := ordPrime K v a
  let π := globalUniformizer v
  let u := π^(-n)*a
  have hu : ordPrime K v u = 0 := by
    rw [show u = π^(-n)*a from rfl,ordPrime_mul,ordPrime_zpow,globalUniformizer_order]
    dsimp [n]
    ring
  have hz : finiteHilbertBit v d u = 0 := by
    by_contra hh
    exact hv ⟨finiteUnitsMap v u,finiteUnitsMap_mem_units v u hu,hh⟩
  have he : a = π^n * u := by
    dsimp [u]
    rw [← mul_assoc,← zpow_add]
    simp
  conv_lhs => rw [he]
  change normBit _ (finiteUnitsMap v (π^n*u)) = _
  rw [map_mul,normBit_mul _ (h.finite_index v d),map_zpow,
    normBit_zpow _ (h.finite_index v d)]
  change (n:ZMod 2) * finiteHilbertBit v d π + finiteHilbertBit v d u = _
  rw [hz,add_zero]

theorem finiteHilbert_support (h : HilbertInput K) (d a : Kˣ) :
    (fun v => finiteHilbertBit v d a).HasFiniteSupport := by
  have he : ∀ᶠ v in cofinite, v ∉ ramifiedPlaces h d :=
    eventually_cofinite.mpr ((ramifiedPlaces h d).finite_toSet.subset (fun v hv => Finset.mem_coe.mpr (not_not.mp hv)))
  exact eventually_cofinite.mp (show ∀ᶠ v in cofinite, finiteHilbertBit v d a = 0 from by
    filter_upwards [he,ordPrime_cofinite a] with v hv ha
    rw [finiteHilbert_unramified h v d a (by simpa using hv),ha,Int.cast_zero,zero_mul])

end SelmerRank
