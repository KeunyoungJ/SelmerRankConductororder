import SelmerRank.LocalResidueQuotient
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false
noncomputable section
open IsDedekindDomain HeightOneSpectrum
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem localResidueQuotient_finite (v : FinitePrime K) (n : ℕ) :
    Finite (LocalIntegers v ⧸ localResidueIdeal v n) :=
  Finite.of_equiv _ (localResidueQuotientEquiv v n).toEquiv

theorem localRing_totallyBounded (v : FinitePrime K) :
    TotallyBounded (LocalIntegers v : Set (LocalField v)) := by
  rw [(Valued.hasBasis_uniformity (LocalField v) (WithZero (Multiplicative ℤ))).totallyBounded_iff]
  intro γ _
  let val := localValuation v
  let r := MonoidWithZeroHom.ValueGroup₀.embedding (f := val.toMonoidWithZeroHom) γ.val
  have hr : r ≠ 0 := by
    exact (map_ne_zero _).mpr γ.ne_zero
  obtain ⟨n,hn⟩ := exists_nat_gt (-r.log)
  have hn' : residueThreshold n < r := by
    rw [residueThreshold,← WithZero.exp_log hr,WithZero.exp_lt_exp]
    omega
  let := localResidueQuotient_finite v n
  let rep (a : LocalIntegers v ⧸ localResidueIdeal v n) : LocalIntegers v :=
    (Ideal.Quotient.mk_surjective a).choose
  have hrep (a : LocalIntegers v ⧸ localResidueIdeal v n) :
      Ideal.Quotient.mk _ (rep a) = a := (Ideal.Quotient.mk_surjective a).choose_spec
  refine ⟨Set.range (fun a => (rep a : LocalField v)),Set.finite_range _,?_⟩
  intro x hx
  let y : LocalIntegers v := ⟨x,hx⟩
  let a := Ideal.Quotient.mk (localResidueIdeal v n) y
  refine Set.mem_iUnion.mpr ⟨rep a,Set.mem_iUnion.mpr ⟨⟨a,rfl⟩,?_⟩⟩
  have h : rep a - y ∈ localResidueIdeal v n := Ideal.Quotient.eq.mp (hrep a)
  have hh : val ((rep a:LocalField v)-x) ≤ residueThreshold n := h
  change (Valued.v : Valuation (LocalField v) (WithZero (Multiplicative ℤ))).restrict ((rep a:LocalField v)-x) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact hh.trans_lt hn'

theorem localRing_isCompact (v : FinitePrime K) :
    IsCompact (LocalIntegers v : Set (LocalField v)) := by
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨localRing_totallyBounded v,?_⟩
  exact (Valued.isClosed_valuationSubring (LocalField v)).isComplete

noncomputable instance localRingCompact (v : FinitePrime K) :
    CompactSpace (LocalIntegers v) :=
  isCompact_iff_compactSpace.mp (localRing_isCompact v)

end SelmerRank
