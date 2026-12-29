import SelmerRank.RootDatumComparison
import SelmerRank.ArchSignLaw
import SelmerRank.TwistCells

set_option autoImplicit false
noncomputable section
open NumberField Filter Set
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev DiscConductorRecord (K : Type) [Field K] [NumberField K] :=
  Σ S : Finset (FinitePrime K), S → ℕ × ℕ

def recordValue (a : DiscConductorRecord K) (v : FinitePrime K) : Option (ℕ × ℕ) :=
  if hv : v ∈ a.1 then some (a.2 ⟨v,hv⟩) else none

theorem recordValue_support (a : DiscConductorRecord K) (v : FinitePrime K) :
    recordValue a v ≠ none ↔ v ∈ a.1 := by
  by_cases hv : v ∈ a.1 <;> simp [recordValue,hv]

theorem recordValue_injective : Function.Injective (recordValue : DiscConductorRecord K → _) := by
  intro a b h
  have he : a.1 = b.1 := by
    ext v
    rw [← recordValue_support,← recordValue_support,h]
  rcases a with ⟨S,f⟩
  rcases b with ⟨T,g⟩
  dsimp at he
  subst T
  congr 1
  funext v
  have hh := congrFun h v.val
  simpa [recordValue,v.property] using hh

theorem recordValue_exists (f : FinitePrime K → Option (ℕ × ℕ))
    (hf : {v | f v ≠ none}.Finite) : ∃ a : DiscConductorRecord K, recordValue a = f := by
  let a : DiscConductorRecord K := ⟨hf.toFinset,fun v => (f v.val).get
    (Option.isSome_iff_ne_none.mpr (hf.mem_toFinset.mp v.property))⟩
  refine ⟨a,?_⟩
  funext v
  by_cases hv : f v ≠ none
  · have hmem : v ∈ a.1 := hf.mem_toFinset.mpr hv
    rw [recordValue,dite_eq_left hmem]
    exact Option.some_get _
  · have hmem : v ∉ a.1 := fun h => hv (hf.mem_toFinset.mp h)
    rw [recordValue,dite_eq_right hmem,not_not.mp hv]

theorem discConductorRecord_countable : Countable (DiscConductorRecord K) := by
  let := finitePrime_countable (K := K)
  infer_instance

def twistSpecialPrimes (H : HilbertInput K) (Γ : FiniteTwistGroup K) : Finset (FinitePrime K) :=
  letI := Γ.property
  letI := Fintype.ofFinite Γ.val
  wildPlaces K ∪ Finset.univ.biUnion (fun d : Γ.val => ramifiedPlaces H (squareClassRepresentative d.val))

theorem wild_subset_twistSpecialPrimes (H : HilbertInput K) (Γ : FiniteTwistGroup K) :
    wildPlaces K ⊆ twistSpecialPrimes H Γ := Finset.subset_union_left

theorem ramified_subset_twistSpecialPrimes (H : HilbertInput K) (Γ : FiniteTwistGroup K) (d : Γ.val) :
    ramifiedPlaces H (squareClassRepresentative d.val) ⊆ twistSpecialPrimes H Γ := by
  let := Γ.property
  let := Fintype.ofFinite Γ.val
  intro v hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,hv⟩)

abbrev RamifiedTestRecord (H : HilbertInput K) (Γ : FiniteTwistGroup K) :=
  ∀ d : Γ.val, (ramifiedPlaces H (squareClassRepresentative d.val)) → RootTestDatum

def classRamifiedRecord {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (E : IsoClass K) : RamifiedTestRecord H Γ :=
  fun d v => localRootTestData R v.val (squareClassRepresentative d.val) (classLocalPair v.val E)

def limitRamifiedRecord {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (x : FiniteLocalSpace K) : RamifiedTestRecord H Γ :=
  fun d v => localRootTestData R v.val (squareClassRepresentative d.val) (x v.val)

def recordCost (H : HilbertInput K) (Γ : FiniteTwistGroup K) (b : RamifiedTestRecord H Γ) (d : Γ.val) : ℝ :=
  ∏ v : (ramifiedPlaces H (squareClassRepresentative d.val)), rootDatumCost v.val (b d v)

theorem recordCost_pos (H : HilbertInput K) (Γ : FiniteTwistGroup K) (b : RamifiedTestRecord H Γ) (d : Γ.val) :
    0 < recordCost H Γ b d := Finset.prod_pos fun v _ => rootDatumCost_pos v.val _

theorem recordCost_class {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (E : IsoClass K) (d : Γ.val) :
    recordCost H Γ (classRamifiedRecord R H Γ E) d = actualTwistCost (hC := hC) H E (squareClassRepresentative d.val) := by
  unfold recordCost classRamifiedRecord actualTwistCost
  simp_rw [rootDatumCost_class R]
  exact Finset.prod_attach (ramifiedPlaces H (squareClassRepresentative d.val))
    (fun v => (actualConductorData hC).localRatio E (squareClassRepresentative d.val) v)

def recordQuotient (a : DiscConductorRecord K) (v : FinitePrime K) : ℕ :=
  if hv : v ∈ a.1 then (a.2 ⟨v,hv⟩).1-(a.2 ⟨v,hv⟩).2 else 0

theorem recordQuotient_class (hC : LocalConductorInput K) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (E : IsoClass K) (a : DiscConductorRecord K)
    (ha : recordValue a = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData E))
    (v : FinitePrime K) :
    recordQuotient a v = quotientExponent hC E v := by
  have he := congrFun ha v
  by_cases hv : v ∈ a.1
  · rw [recordValue,dite_eq_left hv,classRecord_eq] at he
    split_ifs at he with h
    · have he' := Option.some.inj he
      rw [recordQuotient,dite_eq_left hv,he']
      have hh := quotientExponent_eq hC E v
      have hd := primitiveDisc_nonneg v E
      omega
  · rw [recordQuotient,dite_eq_right hv]
    apply (missingRecord_zero_quotient hC _ (wild_subset_twistSpecialPrimes H Γ) E v _).symm
    simpa [recordValue,hv] using he.symm

def recordedAdditiveBound (a : DiscConductorRecord K) : ℝ := additiveProduct a.1

theorem additiveProduct_record_bound (hC : LocalConductorInput K) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (E : IsoClass K) (a : DiscConductorRecord K)
    (ha : recordValue a = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData E)) :
    additiveProduct (tameAdditiveSet E) ≤ recordedAdditiveBound a := by
  have hs : tameAdditiveSet E ⊆ a.1 := by
    intro v hv
    have ⟨ht,hm⟩ := (mem_tameAdditiveSet E v).mp hv
    have hf := actualConductor_le_primitiveDisc hC E v
    rw [WildExponents.exponent,ite_eq_right ht,tameFormula,ite_eq_right hm] at hf
    rw [← recordValue_support,ha,classRecord_eq,ite_eq_left (Or.inr (by omega))]
    simp
  unfold recordedAdditiveBound additiveProduct
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hs
  · intro v _
    positivity [primeNorm_pos v]
  · intro v _ _
    exact one_le_pow₀ (primeNorm_one_le v)

def recordRatioBit (H : HilbertInput K) (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K)
    (b : RamifiedTestRecord H Γ) (s : RealPlaces K → Bool) (d : Γ.val) : ZMod 2 :=
  let u := squareClassRepresentative d.val
  archSignBit u s +
    (∑ v : ramifiedPlaces H u, rootDatumRatio (b d v)) +
    ∑ v ∈ a.1, if v ∈ ramifiedPlaces H u then 0
      else (recordQuotient a v : ZMod 2)*finiteHilbertBit v u (globalUniformizer v)

theorem recordRatioBit_class {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (E : IsoClass K) (a : DiscConductorRecord K)
    (ha : recordValue a = localRecord hC (twistSpecialPrimes H Γ) (classFiniteData E)) (d : Γ.val) :
    recordRatioBit H Γ a (classRamifiedRecord R H Γ E) (classArchSigns E) d =
      classRootRatioBit R H E (squareClassRepresentative d.val) := by
  unfold recordRatioBit classRootRatioBit classRamifiedRecord
  dsimp only
  rw [archSignBit_class]
  simp_rw [recordQuotient_class hC H Γ E a ha,rootDatumRatio_class R H]
  have hsum := Finset.sum_attach (ramifiedPlaces H (squareClassRepresentative d.val))
    (fun v => ramifiedRatioBit R E (squareClassRepresentative d.val) v)
  rw [← hsum]
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := a.1) (by
    intro v hv
    by_contra hn
    have hq := recordQuotient_class hC H Γ E a ha v
    change v ∉ a.1 at hn
    rw [recordQuotient,dite_eq_right hn] at hq
    exact hv (by simp [quotientCharacterBit,← hq]))]
  rfl

end SelmerRank
