import SelmerRank.RootNumbers

set_option autoImplicit false
noncomputable section
open Filter WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem bit_add_self (a : ZMod 2) : a+a = 0 := by
  fin_cases a <;> decide

theorem bit_eq_neg (a : ZMod 2) : -a = a := by
  exact neg_eq_iff_add_eq_zero.mpr (bit_add_self a)

theorem discOrder_bit (hC : LocalConductorInput K) (E : IsoClass K)
    (v : FinitePrime K) :
    ((actualConductorData hC).exponent E v : ZMod 2) +
      (ordPrime K v (shortCurve E.out).Δ' : ZMod 2) =
      (quotientExponent hC E v : ZMod 2) := by
  have he : primitiveDisc v E =
      ordPrime K v (shortCurve E.out).Δ' - 12 * contentOrder v E.out := by
    nth_rw 1 [← Quotient.out_eq E]
    rfl
  have hh := congrArg (fun n : ℤ => (n : ZMod 2)) (quotientExponent_eq hC E v)
  push_cast at hh
  rw [he] at hh
  push_cast at hh
  have hz : (12 : ZMod 2) = 0 := by decide
  rw [hz,zero_mul,sub_zero,sub_eq_add_neg,bit_eq_neg] at hh
  rw [hh,add_comm]

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)

def ramifiedRatioBit (E : IsoClass K) (d : Kˣ) (v : FinitePrime K) : ZMod 2 :=
  finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v +
    finiteHilbertBit v d (shortCurve E.out).Δ'

def quotientCharacterBit (H : HilbertInput K) (E : IsoClass K) (d : Kˣ)
    (v : FinitePrime K) : ZMod 2 :=
  if v ∈ ramifiedPlaces H d then 0 else
    (quotientExponent hC E v : ZMod 2) * finiteHilbertBit v d (globalUniformizer v)

theorem quotientCharacterBit_support (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) :
    (quotientCharacterBit (hC := hC) H E d).HasFiniteSupport :=
  (eventually_cofinite.mp (quotientExponent_cofinite hC E)).subset
    (fun v hv hz => hv (by simp [quotientCharacterBit,hz]))

theorem ramifiedRatioBit_support (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) :
    (fun v => if v ∈ ramifiedPlaces H d then ramifiedRatioBit R E d v else 0).HasFiniteSupport :=
  (ramifiedPlaces H d).finite_toSet.subset (by
    intro v hv
    by_contra hn
    exact hv (ite_eq_right hn))

theorem ratioBit_local (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) (v : FinitePrime K) :
    finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v +
      finiteHilbertBit v d (shortCurve E.out).Δ' =
    (if v ∈ ramifiedPlaces H d then ramifiedRatioBit R E d v else 0) +
      quotientCharacterBit (hC := hC) H E d v := by
  by_cases hv : v ∈ ramifiedPlaces H d
  · simp [hv,ramifiedRatioBit,quotientCharacterBit]
  · have hu : ¬ finiteRamified v d := by simpa using hv
    rw [(actualUnramifiedTwist R E d v hu).2,finiteHilbert_unramified H v d (shortCurve E.out).Δ' hu,
      ← add_mul,discOrder_bit,quotientCharacterBit,ite_eq_right hv,ite_eq_right hv,zero_add]

/-- The twisted root-number ratio in additive Z/2 notation. The last term has finite
support controlled by the actual discriminant/conductor quotient ideal. -/
theorem globalRootRatio (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) :
    globalRootBit R (twist (squareClass d) E) + globalRootBit R E =
      (∑ w : NumberField.InfinitePlace K, archHilbertBit w d (shortCurve E.out).Δ') +
        (∑ v ∈ ramifiedPlaces H d, ramifiedRatioBit R E d v) +
        ∑ᶠ v, quotientCharacterBit (hC := hC) H E d v := by
  let a := (shortCurve E.out).Δ'
  let f := fun v => finiteRootBit R (twist (squareClass d) E) v + finiteRootBit R E v
  let g := fun v => finiteHilbertBit v d a
  let r := fun v => if v ∈ ramifiedPlaces H d then ramifiedRatioBit R E d v else 0
  let q := quotientCharacterBit (hC := hC) H E d
  have hf : f.HasFiniteSupport := (finiteRootBit_support R _).add (finiteRootBit_support R _)
  have hg : g.HasFiniteSupport := finiteHilbert_support H d a
  have hr : r.HasFiniteSupport := ramifiedRatioBit_support R H E d
  have hq : q.HasFiniteSupport := quotientCharacterBit_support H E d
  have he := congrArg (fun F : FinitePrime K → ZMod 2 => ∑ᶠ v, F v)
    (funext (ratioBit_local R H E d))
  change (∑ᶠ v, (f v + g v)) = (∑ᶠ v, (r v + q v)) at he
  rw [finsum_add_distrib hf hg,finsum_add_distrib hr hq] at he
  have hrec := H.reciprocity d a
  change (∑ᶠ v, g v) + (∑ w : NumberField.InfinitePlace K, archHilbertBit w d a) = 0 at hrec
  have hsum : (∑ᶠ v, r v) = ∑ v ∈ ramifiedPlaces H d, ramifiedRatioBit R E d v := by
    rw [finsum_eq_sum_of_support_subset r (s := ramifiedPlaces H d) (by
      intro v hv; by_contra hn; exact hv (ite_eq_right hn))]
    apply Finset.sum_congr rfl
    intro v hv
    exact ite_eq_left hv
  rw [globalRootBit_twist_add]
  change (∑ᶠ v, f v) = _ + _ + (∑ᶠ v, q v)
  rw [← hsum,add_assoc,← he,← add_assoc,add_comm _ (∑ᶠ v, f v),add_assoc,add_comm _ (∑ᶠ v, g v),
    hrec,add_zero]

end SelmerRank
