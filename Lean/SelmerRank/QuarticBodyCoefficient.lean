import SelmerRank.QuarticBodyLabels

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable {P D : Type} (a : IntegralContent K) (S : Finset (FinitePrime K))
  (I : NonzeroIntegralIdeal K) (c : ℕ)

def quarticRecordWitness (r : QuarticRecordResidues S I c) (y : AdelicVectors K 5) : Prop :=
  quarticRecordGood y ∧ quarticRecordSelected S I y ∧ quarticRecordResidue S I c y = r

def quarticRecordLift (r : QuarticRecordResidues S I c) : AdelicVectors K 5 :=
  if h : ∃ y, quarticRecordWitness S I c r y then h.choose else 0

theorem quarticRecordLift_spec (r : QuarticRecordResidues S I c)
    (h : ∃ y, quarticRecordWitness S I c r y) :
    quarticRecordWitness S I c r (quarticRecordLift S I c r) := by
  rw [quarticRecordLift,dite_eq_left h]
  exact h.choose_spec

def quarticRecordCoefficient (u : QuarticBodyLabels K c → ℝ)
    (z : QuarticRecordCylinders S I c) : ℝ :=
  if (∃ y, quarticRecordWitness S I c z.2 y) ∧ z.1.val ⊆ idealPrimeSupport I \ S then
    (-1:ℝ)^((idealPrimeSupport I \ S) \ z.1.val).card *
      signedRecordWeight S (quarticRecordPlaceWeight a) (fun y J => u (quarticBodyLabels c y J))
        (quarticRecordLift S I c z.2) z.1.val
  else 0

theorem quarticRecordCoefficient_abs (u : QuarticBodyLabels K c → ℝ) (hu : ∀ l, |u l| ≤ 1)
    (z : QuarticRecordCylinders S I c) : |quarticRecordCoefficient a S I c u z| ≤ 1 := by
  unfold quarticRecordCoefficient
  split
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact signedRecordWeight_abs S _ _ (quarticRecordPlaceWeight_abs a)
      (fun y J => hu (quarticBodyLabels c y J)) _ _
  · simp

def quarticRecordParameter (t : QuarticBodyLabels K c → P) (z : QuarticRecordCylinders S I c) : P :=
  t (quarticBodyLabels c (quarticRecordLift S I c z.2) (S ∪ z.1.val))

def quarticBodyAux (Ω : (P × ArchPair K) × D → Prop)
    (u : QuarticBodyLabels K c → ℝ) (t : QuarticBodyLabels K c → P)
    (p : ArchPair K) (y : AdelicVectors K 5) (J : Finset (FinitePrime K)) : ℝ :=
  if ∃ d, Ω ((t (quarticBodyLabels c y J),p),d) then u (quarticBodyLabels c y J) else 0

theorem quarticBodyAux_abs (Ω : (P × ArchPair K) × D → Prop)
    (u : QuarticBodyLabels K c → ℝ) (hu : ∀ l, |u l| ≤ 1)
    (t : QuarticBodyLabels K c → P) (p : ArchPair K) (y : AdelicVectors K 5)
    (J : Finset (FinitePrime K)) : |quarticBodyAux c Ω u t p y J| ≤ 1 := by
  unfold quarticBodyAux
  split
  · apply hu
  · simp

variable (Ω : (P × ArchPair K) × D → Prop) (u : QuarticBodyLabels K c → ℝ)
  (t : QuarticBodyLabels K c → P) (p : ArchPair K)

def quarticRecordSummand (z : QuarticRecordCylinders S I c) : ℝ :=
  if ∃ d, Ω ((quarticRecordParameter S I c t z,p),d) then
    quarticRecordCoefficient a S I c u z else 0

theorem quarticRecordSummand_eq (hc : quarticBodyPrecision a ≤ c)
    (y : AdelicVectors K 5) (hy : quarticRecordGood y) (J : RecordSubset I) :
    quarticRecordSummand a S I c Ω u t p (J,quarticRecordResidue S I c y) =
      if quarticRecordSelected S I y ∧ J.val ⊆ idealPrimeSupport I \ S then
        (-1:ℝ)^((idealPrimeSupport I \ S) \ J.val).card *
          signedRecordWeight S (quarticRecordPlaceWeight a) (quarticBodyAux c Ω u t p) y J.val
      else 0 := by
  let r := quarticRecordResidue S I c y
  let x := quarticRecordLift S I c r
  have hsel : (∃ z, quarticRecordWitness S I c r z) ↔ quarticRecordSelected S I y := by
    constructor
    · rintro ⟨z,hz,hs,he⟩
      exact (quarticRecordSelected_residue a c hc S I hz hy hs he).1
    · exact fun hs => ⟨y,hy,hs,rfl⟩
  by_cases h : quarticRecordSelected S I y ∧ J.val ⊆ idealPrimeSupport I \ S
  · have hex := hsel.mpr h.1
    obtain ⟨hx,hxs,hxr⟩ := quarticRecordLift_spec S I c r hex
    obtain ⟨_,hw,hl⟩ := quarticRecordSelected_residue a c hc S I hx hy hxs hxr
    have hJ : S ∪ J.val ⊆ QuarticRecordPlaces S I :=
      Finset.union_subset_union (Finset.Subset.refl _) J.property
    have he := hl _ hJ
    have hs : (∏ v ∈ S,quarticRecordPlaceWeight a x v) = ∏ v ∈ S,quarticRecordPlaceWeight a y v :=
      Finset.prod_congr rfl (fun v hv => hw v (Finset.mem_union_left _ hv))
    have hj : (∏ v ∈ J.val,quarticRecordPlaceWeight a x v) = ∏ v ∈ J.val,quarticRecordPlaceWeight a y v :=
      Finset.prod_congr rfl (fun v hv => hw v (Finset.mem_union_right _ (J.property hv)))
    rw [ite_eq_left h,quarticRecordSummand,quarticRecordParameter,quarticRecordCoefficient]
    dsimp only
    rw [ite_eq_left (And.intro hex h.2),signedRecordWeight,signedRecordWeight,quarticBodyAux]
    change (if ∃ d, Ω ((t (quarticBodyLabels c x (S ∪ J.val)),p),d) then
      (-1:ℝ)^((idealPrimeSupport I \ S) \ J.val).card *
      ((∏ v ∈ S,quarticRecordPlaceWeight a x v) * (∏ v ∈ J.val,quarticRecordPlaceWeight a x v) *
        u (quarticBodyLabels c x (S ∪ J.val))) else 0) = _
    change quarticBodyLabels c x (S ∪ J.val) = _ at he
    rw [he,hs,hj]
    split <;> simp
  · have hn : ¬((∃ z, quarticRecordWitness S I c r z) ∧ J.val ⊆ idealPrimeSupport I \ S) :=
      fun hh => h ⟨hsel.mp hh.1,hh.2⟩
    rw [ite_eq_right h,quarticRecordSummand,quarticRecordCoefficient]
    dsimp only
    rw [ite_eq_right hn,ite_self]

end SelmerRank.QuarticPoint
