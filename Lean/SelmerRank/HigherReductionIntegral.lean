import SelmerRank.HigherReductionSlope

/-! Integral affine points reduce compatibly with addition, including
the case when the residue line is vertical. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A) [W.IsElliptic]
local notation "φ" => IsLocalRing.residue A
local notation "E" => W.map A.subtype
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map A.subtype))

theorem reduction_neg (Q : P) : pointReduction A W (-Q) = -pointReduction A W Q := by
  cases Q with
  | zero => simp [←Affine.Point.zero_def,pointReduction_zero]
  | some x y h =>
    rw [Affine.Point.neg_some]
    by_cases e : x ∈ A ∧ y ∈ A
    · let X : A := ⟨x,e.1⟩
      let Y : A := ⟨y,e.2⟩
      let Z := W.toAffine.negY X Y
      have hz : (E).toAffine.negY x y ∈ A := Z.property
      obtain ⟨h₁,he₁⟩ := pointReduction_some_integral A W h e.1 e.2
      obtain ⟨h₂,he₂⟩ := pointReduction_some_integral A W _ e.1 hz
      rw [he₁,he₂,Affine.Point.neg_some]
      have hs : φ Z = (W.map φ).toAffine.negY (φ X) (φ Y) := by
        simp [Z,Affine.negY]
      exact Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr ⟨rfl,hs⟩
    · have hn : ¬(x ∈ A ∧ (E).toAffine.negY x y ∈ A) := by
        intro h'
        apply e
        refine ⟨h'.1,?_⟩
        rw [←(E).toAffine.negY_negY x y,Affine.negY]
        exact sub_mem (sub_mem (neg_mem h'.2) (mul_mem W.a₁.property h'.1)) W.a₃.property
      rw [pointReduction_some_nonintegral A W _ hn,pointReduction_some_nonintegral A W _ e,neg_zero]

theorem reduction_integral_add (x y u v : A)
    (h : (E).toAffine.Nonsingular x y) (h' : (E).toAffine.Nonsingular u v) :
    pointReduction A W (Affine.Point.some _ _ h + Affine.Point.some _ _ h') =
      pointReduction A W (Affine.Point.some _ _ h) + pointReduction A W (Affine.Point.some _ _ h') := by
  obtain ⟨hx,he⟩ := pointReduction_some_integral A W h x.property y.property
  obtain ⟨hu,he'⟩ := pointReduction_some_integral A W h' u.property v.property
  rw [he,he']
  by_cases hn : (x:L) = u ∧ (y:L) = (E).toAffine.negY u v
  · have h₁ : x = u := Subtype.ext hn.1
    have h₂ : y = W.toAffine.negY u v := Subtype.ext hn.2
    rw [Affine.Point.add_of_Y_eq hn.1 hn.2,pointReduction_zero,Affine.Point.add_of_Y_eq
      (congrArg φ h₁) (by simpa [Affine.negY] using congrArg φ h₂)]
  rw [Affine.Point.add_some hn]
  let m := (E).toAffine.slope x u y v
  obtain ⟨h₁,h₂⟩ := slope_relations E _ _ _ _ h.1 h'.1 hn
  by_cases hm : m ∈ A
  · let b : A := ⟨m,hm⟩
    obtain ⟨hn',hs⟩ := slope_integral_residue A W x y u v b hx hu h₁ h₂
    rw [Affine.Point.add_some hn']
    let p := W.toAffine.addX x u b
    let q := W.toAffine.addY x u y b
    have hp : (E).toAffine.addX x u m ∈ A := p.property
    have hq : (E).toAffine.addY x u y m ∈ A := q.property
    obtain ⟨h₃,he₃⟩ := pointReduction_some_integral A W _ hp hq
    rw [he₃]
    have ha : φ p = (W.map φ).toAffine.addX (φ x) (φ u) ((W.map φ).toAffine.slope (φ x) (φ u) (φ y) (φ v)) := by
      simp [p,hs]
    have hb : φ q = (W.map φ).toAffine.addY (φ x) (φ u) (φ y) ((W.map φ).toAffine.slope (φ x) (φ u) (φ y) (φ v)) := by
      simp [q,hs,Affine.addY]
    rw [Affine.Point.some.injEq]
    exact ⟨ha,hb⟩
  obtain ⟨hx',hy'⟩ := slope_pole_residue A W x y u v m hm h₁ h₂
  rw [Affine.Point.add_of_Y_eq hx' hy']
  exact pointReduction_some_nonintegral A W _ (fun e => slope_pole_sum A W x u m hm e.1)

theorem reduction_nonzero_add (Q R : P) (hq : pointReduction A W Q ≠ 0)
    (hr : pointReduction A W R ≠ 0) :
    pointReduction A W (Q+R) = pointReduction A W Q + pointReduction A W R := by
  cases Q with
  | zero => exact (hq rfl).elim
  | some x y h =>
    cases R with
    | zero => exact (hr rfl).elim
    | some u v h' =>
      have h₁ : x ∈ A ∧ y ∈ A :=
        not_not.mp (mt (reduction_kernel_iff A W x y h).mpr hq)
      have h₂ : u ∈ A ∧ v ∈ A :=
        not_not.mp (mt (reduction_kernel_iff A W u v h').mpr hr)
      exact reduction_integral_add A W ⟨x,h₁.1⟩ ⟨y,h₁.2⟩ ⟨u,h₂.1⟩ ⟨v,h₂.2⟩ h h'

theorem reduction_mixed_add (Q R : P) (hq : pointReduction A W Q = 0)
    (hr : pointReduction A W R ≠ 0) :
    pointReduction A W (Q+R) = pointReduction A W R := by
  have hs : pointReduction A W (Q+R) ≠ 0 := by
    intro e
    have ht := (reduction_kernel_add A W (-Q) (Q+R)
      (by rw [reduction_neg,hq,neg_zero]) e).1
    rw [neg_add_cancel_left] at ht
    exact hr ht
  have ht := reduction_nonzero_add A W (Q+R) (-R) hs (by rw [reduction_neg]; exact neg_ne_zero.mpr hr)
  rw [add_neg_cancel_right,hq,reduction_neg,←sub_eq_add_neg] at ht
  exact sub_eq_zero.mp ht.symm

theorem reduction_add (Q R : P) :
    pointReduction A W (Q+R) = pointReduction A W Q + pointReduction A W R := by
  by_cases hq : pointReduction A W Q = 0
  · rw [hq,zero_add]
    by_cases hr : pointReduction A W R = 0
    · exact (reduction_kernel_add A W Q R hq hr).1.trans hr.symm
    exact reduction_mixed_add A W Q R hq hr
  by_cases hr : pointReduction A W R = 0
  · rw [hr,add_zero,add_comm Q R]
    exact reduction_mixed_add A W R Q hr hq
  exact reduction_nonzero_add A W Q R hq hr

theorem reduction_law_direct (K : Type) [Field K] [NumberField K] : ReductionLawInput K := by
  intro v B U _
  refine ⟨{ toFun := pointReduction B.val U, map_zero' := rfl, map_add' := reduction_add B.val U },fun _ => rfl,?_⟩
  intro m hm Q ht he
  exact reduction_kernel_torsion B.val U Q he m hm ht


end SelmerRank.HigherRecord
