import SelmerRank.CellProductMass
import SelmerRank.TwistPositiveGroup

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField Classical ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev LocalCellSignature (H : HilbertInput K) (Γ : FiniteTwistGroup K) (v : FinitePrime K) :=
  (ℕ × ℕ) × (∀ d : Γ.val, (v ∈ ramifiedPlaces H (squareClassRepresentative d.val)) → RootTestDatum)

def localCellSignature {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    LocalCellSignature H Γ v :=
  (localDiscConductorData hC v p,fun d _ => localRootTestData R v (squareClassRepresentative d.val) p)

theorem localCellSignature_countable (H : HilbertInput K) (Γ : FiniteTwistGroup K) (v : FinitePrime K) :
    Countable (LocalCellSignature H Γ v) := by
  let := Γ.property
  infer_instance

theorem positive_signature_fiber {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (v : FinitePrime K) (A : Set (LocalIntegers v × LocalIntegers v))
    (hA : 0 < localWeightedProbability hC (5/6) v A) :
    ∃ p ∈ A, 0 < localWeightedProbability hC (5/6) v {q ∈ A | localCellSignature R H Γ v q = localCellSignature R H Γ v p} := by
  let := localCellSignature_countable H Γ v
  have he : A = ⋃ l : LocalCellSignature H Γ v, {q ∈ A | localCellSignature R H Γ v q = l} := by ext q; simp
  have hA' : localWeightedProbability hC (5/6) v (⋃ l : LocalCellSignature H Γ v,
      {q ∈ A | localCellSignature R H Γ v q = l}) ≠ 0 := by rw [← he]; exact hA.ne'
  obtain ⟨l,hl⟩ := exists_measure_pos_of_not_measure_iUnion_null hA'
  obtain ⟨p,hp,he'⟩ : {q ∈ A | localCellSignature R H Γ v q = l}.Nonempty :=
    nonempty_of_measure_ne_zero hl.ne'
  exact ⟨p,hp,by rw [he']; exact hl⟩

def replaceDiscRecord (a : DiscConductorRecord K) (v : FinitePrime K) (p : ℕ × ℕ) : DiscConductorRecord K :=
  ⟨a.1,fun w => if w.val = v then p else a.2 w⟩

def replaceRamifiedRecord (H : HilbertInput K) (Γ : FiniteTwistGroup K) (b : RamifiedTestRecord H Γ)
    (v : FinitePrime K) (l : Γ.val → RootTestDatum) : RamifiedTestRecord H Γ :=
  fun d w => if w.val = v then l d else b d w

theorem replaceDiscRecord_other (a : DiscConductorRecord K) (v w : FinitePrime K) (p : ℕ × ℕ)
    (h : w ≠ v) : recordValue (replaceDiscRecord a v p) w = recordValue a w := by
  unfold recordValue replaceDiscRecord
  by_cases hw : w ∈ a.1 <;> simp [hw,h]

theorem replaceDiscRecord_self (a : DiscConductorRecord K) (v : FinitePrime K) (p : ℕ × ℕ)
    (hv : v ∈ a.1) : recordValue (replaceDiscRecord a v p) v = some p := by
  unfold recordValue replaceDiscRecord
  simp [hv]

theorem replaceDiscRecord_quotient_other (a : DiscConductorRecord K) (v w : FinitePrime K)
    (p : ℕ × ℕ) (h : w ≠ v) :
    recordQuotient (replaceDiscRecord a v p) w = recordQuotient a w := by
  unfold recordQuotient replaceDiscRecord
  by_cases hw : w ∈ a.1 <;> simp [hw,h]

theorem cellLocalEvent_replace_other {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K)
    (b : RamifiedTestRecord H Γ) (v w : FinitePrime K) (p : ℕ × ℕ) (l : Γ.val → RootTestDatum)
    (h : w ≠ v) :
    cellLocalEvent R H Γ (replaceDiscRecord a v p) (replaceRamifiedRecord H Γ b v l) w =
      cellLocalEvent R H Γ a b w := by
  ext q
  simp [cellLocalEvent,replaceDiscRecord_other a v w p h,replaceRamifiedRecord,h]

theorem cellLocalEvent_replace_self {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K)
    (b : RamifiedTestRecord H Γ) (v : FinitePrime K) (hv : v ∈ a.1)
    (hS : v ∈ twistSpecialPrimes H Γ) (p q : LocalIntegers v × LocalIntegers v)
    (hq : q ∈ localGoodPair v) (he : localCellSignature R H Γ v q = localCellSignature R H Γ v p) :
    q ∈ cellLocalEvent R H Γ (replaceDiscRecord a v (localDiscConductorData hC v p))
      (replaceRamifiedRecord H Γ b v (fun d => localRootTestData R v (squareClassRepresentative d.val) p)) v := by
  refine ⟨hq,?_,?_⟩
  · rw [replaceDiscRecord_self _ _ _ hv,localRecordAt,ite_eq_left (Or.inl hS)]
    exact congrArg (fun x : LocalCellSignature H Γ v => some x.1) he
  · intro d hv'
    unfold replaceRamifiedRecord
    rw [ite_eq_left rfl]
    exact congrArg (fun x : LocalCellSignature H Γ v => x.2 d hv') he

theorem recordRatioBit_replace (H : HilbertInput K) (Γ : FiniteTwistGroup K) (a : DiscConductorRecord K)
    (b : RamifiedTestRecord H Γ) (s : RealPlaces K → Bool) (d : Γ.val)
    (v : FinitePrime K) (hv : v ∈ ramifiedPlaces H (squareClassRepresentative d.val))
    (p : ℕ × ℕ) (l : Γ.val → RootTestDatum) :
    recordRatioBit H Γ (replaceDiscRecord a v p) (replaceRamifiedRecord H Γ b v l) s d =
      recordRatioBit H Γ a b s d + rootDatumRatio (b d ⟨v,hv⟩) + rootDatumRatio (l d) := by
  unfold recordRatioBit
  dsimp only
  have hquot : (∑ w ∈ (replaceDiscRecord a v p).1, if w ∈ ramifiedPlaces H (squareClassRepresentative d.val) then 0
      else (recordQuotient (replaceDiscRecord a v p) w:ZMod 2)*finiteHilbertBit w (squareClassRepresentative d.val) (globalUniformizer w)) =
      ∑ w ∈ a.1, if w ∈ ramifiedPlaces H (squareClassRepresentative d.val) then 0
      else (recordQuotient a w:ZMod 2)*finiteHilbertBit w (squareClassRepresentative d.val) (globalUniformizer w) := by
    apply Finset.sum_congr rfl
    intro w hw
    by_cases he : w = v
    · subst w
      rw [ite_eq_left hv,ite_eq_left hv]
    · rw [replaceDiscRecord_quotient_other a v w p he]
  rw [hquot]
  let w : (ramifiedPlaces H (squareClassRepresentative d.val)) := ⟨v,hv⟩
  let f := fun z : (ramifiedPlaces H (squareClassRepresentative d.val)) => rootDatumRatio (b d z)
  let g := fun z : (ramifiedPlaces H (squareClassRepresentative d.val)) =>
    rootDatumRatio (replaceRamifiedRecord H Γ b v l d z)
  have hsum : ∑ z, g z = (∑ z, f z)+rootDatumRatio (b d w)+rootDatumRatio (l d) := by
    rw [← Finset.sum_erase_add Finset.univ g (Finset.mem_univ w),
      ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ w)]
    have he : ∑ z ∈ Finset.univ.erase w, g z = ∑ z ∈ Finset.univ.erase w, f z := by
      apply Finset.sum_congr rfl
      intro z hz
      have hn : z.val ≠ v := fun h => (Finset.ne_of_mem_erase hz) (Subtype.ext h)
      simp [g,f,replaceRamifiedRecord,hn]
    rw [he]
    have hg : g w = rootDatumRatio (l d) := by simp [g,w,replaceRamifiedRecord]
    rw [hg]
    change _ = (∑ z ∈ Finset.univ.erase w, f z)+f w+f w+_
    rw [add_assoc _ (f w) (f w),bit_add_self,add_zero]
  rw [hsum]
  ring

end SelmerRank
