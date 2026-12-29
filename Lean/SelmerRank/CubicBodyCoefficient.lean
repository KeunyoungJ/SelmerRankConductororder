import SelmerRank.CubicBodyLabels
import SelmerRank.CubicActualRecordWeight

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]


abbrev CubicRecordCylinders (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ) :=
  RecordSubset I × CubicRecordResidues S I c

variable {P D X : Type} (a : IntegralContent K) (S : Finset (FinitePrime K))
  (I : NonzeroIntegralIdeal K) (c : ℕ)

def cubicRecordWitness (r : CubicRecordResidues S I c) (y : AdelicVectors K 10) : Prop :=
  cubicRecordGood y ∧ cubicRecordSelected S I y ∧ cubicRecordResidue S I c y = r

def cubicRecordLift (r : CubicRecordResidues S I c) : AdelicVectors K 10 :=
  if h : ∃ y, cubicRecordWitness S I c r y then h.choose else 0

theorem cubicRecordLift_spec (r : CubicRecordResidues S I c)
    (h : ∃ y, cubicRecordWitness S I c r y) :
    cubicRecordWitness S I c r (cubicRecordLift S I c r) := by
  rw [cubicRecordLift,dite_eq_left h]
  exact h.choose_spec

def cubicRecordCoefficient (u : CubicBodyLabels K c → ℝ)
    (z : CubicRecordCylinders S I c) : ℝ :=
  if (∃ y, cubicRecordWitness S I c z.2 y) ∧ z.1.val ⊆ idealPrimeSupport I \ S then
    (-1:ℝ)^((idealPrimeSupport I \ S) \ z.1.val).card *
      signedRecordWeight S (cubicRecordPlaceWeight a) (fun y J => u (cubicBodyLabels c y J))
        (cubicRecordLift S I c z.2) z.1.val
  else 0

theorem cubicRecordCoefficient_abs (u : CubicBodyLabels K c → ℝ) (hu : ∀ l, |u l| ≤ 1)
    (z : CubicRecordCylinders S I c) : |cubicRecordCoefficient a S I c u z| ≤ 1 := by
  unfold cubicRecordCoefficient
  split
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact signedRecordWeight_abs S _ _ (cubicRecordPlaceWeight_abs a)
      (fun y J => hu (cubicBodyLabels c y J)) _ _
  · simp

def cubicRecordParameter (t : CubicBodyLabels K c → P) (z : CubicRecordCylinders S I c) : P :=
  t (cubicBodyLabels c (cubicRecordLift S I c z.2) (S ∪ z.1.val))

def cubicBodyAux (Ω : (P × X) × D → Prop)
    (u : CubicBodyLabels K c → ℝ) (t : CubicBodyLabels K c → P)
    (p : X) (y : AdelicVectors K 10) (J : Finset (FinitePrime K)) : ℝ :=
  if ∃ d, Ω ((t (cubicBodyLabels c y J),p),d) then u (cubicBodyLabels c y J) else 0

theorem cubicBodyAux_abs (Ω : (P × X) × D → Prop)
    (u : CubicBodyLabels K c → ℝ) (hu : ∀ l, |u l| ≤ 1)
    (t : CubicBodyLabels K c → P) (p : X) (y : AdelicVectors K 10)
    (J : Finset (FinitePrime K)) : |cubicBodyAux c Ω u t p y J| ≤ 1 := by
  unfold cubicBodyAux
  split
  · apply hu
  · simp

variable (Ω : (P × X) × D → Prop) (u : CubicBodyLabels K c → ℝ)
  (t : CubicBodyLabels K c → P) (p : X)

def cubicRecordSummand (z : CubicRecordCylinders S I c) : ℝ :=
  if ∃ d, Ω ((cubicRecordParameter S I c t z,p),d) then
    cubicRecordCoefficient a S I c u z else 0

theorem cubicRecordSummand_eq (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v) (hc : 6 ≤ c)
    (y : AdelicVectors K 10) (hy : cubicRecordGood y) (J : RecordSubset I) :
    cubicRecordSummand a S I c Ω u t p (J,cubicRecordResidue S I c y) =
      if cubicRecordSelected S I y ∧ J.val ⊆ idealPrimeSupport I \ S then
        (-1:ℝ)^((idealPrimeSupport I \ S) \ J.val).card *
          signedRecordWeight S (cubicRecordPlaceWeight a) (cubicBodyAux c Ω u t p) y J.val
      else 0 := by
  let r := cubicRecordResidue S I c y
  let x := cubicRecordLift S I c r
  have hsel : (∃ z, cubicRecordWitness S I c r z) ↔ cubicRecordSelected S I y := by
    constructor
    · rintro ⟨z,hz,hs,he⟩
      exact (cubicRecordSelected_residue a c hInv hc S I hz hy hs he).1
    · exact fun hs => ⟨y,hy,hs,rfl⟩
  by_cases h : cubicRecordSelected S I y ∧ J.val ⊆ idealPrimeSupport I \ S
  · have hex := hsel.mpr h.1
    obtain ⟨hx,hxs,hxr⟩ := cubicRecordLift_spec S I c r hex
    obtain ⟨_,hw,hl⟩ := cubicRecordSelected_residue a c hInv hc S I hx hy hxs hxr
    have hJ : S ∪ J.val ⊆ CubicRecordPlaces S I :=
      Finset.union_subset_union (Finset.Subset.refl _) J.property
    have he := hl _ hJ
    have hs : (∏ v ∈ S,cubicRecordPlaceWeight a x v) = ∏ v ∈ S,cubicRecordPlaceWeight a y v :=
      Finset.prod_congr rfl (fun v hv => hw v (Finset.mem_union_left _ hv))
    have hj : (∏ v ∈ J.val,cubicRecordPlaceWeight a x v) = ∏ v ∈ J.val,cubicRecordPlaceWeight a y v :=
      Finset.prod_congr rfl (fun v hv => hw v (Finset.mem_union_right _ (J.property hv)))
    rw [ite_eq_left h,cubicRecordSummand,cubicRecordParameter,cubicRecordCoefficient]
    dsimp only
    rw [ite_eq_left (And.intro hex h.2),signedRecordWeight,signedRecordWeight,cubicBodyAux]
    change (if ∃ d, Ω ((t (cubicBodyLabels c x (S ∪ J.val)),p),d) then
      (-1:ℝ)^((idealPrimeSupport I \ S) \ J.val).card *
      ((∏ v ∈ S,cubicRecordPlaceWeight a x v) * (∏ v ∈ J.val,cubicRecordPlaceWeight a x v) *
        u (cubicBodyLabels c x (S ∪ J.val))) else 0) = _
    change cubicBodyLabels c x (S ∪ J.val) = _ at he
    rw [he,hs,hj]
    split <;> simp
  · have hn : ¬((∃ z, cubicRecordWitness S I c r z) ∧ J.val ⊆ idealPrimeSupport I \ S) :=
      fun hh => h ⟨hsel.mp hh.1,hh.2⟩
    rw [ite_eq_right h,cubicRecordSummand,cubicRecordCoefficient]
    dsimp only
    rw [ite_eq_right hn,ite_self]

end SelmerRank.CubicPoint
