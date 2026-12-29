import SelmerRank.QuarticShellWindowSupport
import SelmerRank.QuarticArithmeticArchCount
import SelmerRank.QuarticBadRecord
import SelmerRank.QuarticNormalizedRecordWeight

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


local instance bodyCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

/-- The archimedean invariant pair is forced even when a rational point
is counted without imposing any finite-place solubility test. -/
def quarticBodyPair (f : BinaryQuartic K) : ArchPair K :=
  (mixedEmbedding K f.normalizedA,mixedEmbedding K f.normalizedB)

theorem quarticBodyPair_invariants (f : BinaryQuartic K) (v : InfinitePlace K) :
    (quarticArchEmbedding f v).normalizedA = archCompletionOfMixed v (quarticBodyPair f).1 ∧
      (quarticArchEmbedding f v).normalizedB = archCompletionOfMixed v (quarticBodyPair f).2 := by
  simp [quarticBodyPair,quarticArchEmbedding,archCompletionOfMixed_rational,
    BinaryQuartic.normalizedA,BinaryQuartic.normalizedB,f.map_I,f.map_J,map_div₀,map_neg,map_ofNat]

theorem quarticBodyPair_eq {σ b : ArchSectionLabels K} {p : ArchPair K}
    {hp : archRegular p} {s : ℝ} {hs : 0 < s} {g : QuarticArchGroup K} {f : BinaryQuartic K}
    (h : archActualWindow σ b p hp s hs g (quarticArchEmbedding f)) :
    quarticBodyPair f = p := by
  have hh := archActualWindow_invariants h
  exact Prod.ext
    (archCompletionOfMixed_ext (fun v => (quarticBodyPair_invariants f v).1.symm.trans (hh v).1))
    (archCompletionOfMixed_ext (fun v => (quarticBodyPair_invariants f v).2.symm.trans (hh v).2))

def quarticBodyLabel (σ b : ArchSectionLabels K) (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (f : BinaryQuartic K) : Prop :=
  quarticMixedCoeffs f ∈ quarticShellWindow (fun _ : (ℝ × ArchPair K) × ℝ => True) σ b a Z hZ g 0

theorem quarticBodyLabel_iff (σ b : ArchSectionLabels K) (a : IntegralContent K)
    (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K) (f : BinaryQuartic K) :
    quarticBodyLabel σ b a Z hZ g f ↔
      ∃ hp : quarticShellSlice a Z (quarticBodyPair f),
        archActualWindow σ b (quarticBodyPair f) hp.1.1 (archQuarticScale K Z)
          (archQuarticScale_pos K hZ) g (quarticArchEmbedding f) := by
  have he : archQuarticOfMixed (quarticMixedCoeffs f) = quarticArchEmbedding f :=
    archQuarticOfMixed_rational f
  constructor
  · rintro ⟨p,hp,_,h⟩
    rw [he] at h
    obtain rfl := quarticBodyPair_eq h
    exact ⟨hp,h⟩
  · rintro ⟨hp,h⟩
    exact ⟨_,hp,⟨0,trivial⟩,by rw [he]; exact h⟩

theorem quarticShellWindow_rational {P D : Type} (Ω : (P × ArchPair K) × D → Prop)
    (σ b : ArchSectionLabels K) (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (t : P) (f : BinaryQuartic K) :
    quarticMixedCoeffs f ∈ quarticShellWindow Ω σ b a Z hZ g t ↔
      quarticBodyLabel σ b a Z hZ g f ∧ ∃ d, Ω ((t,quarticBodyPair f),d) := by
  have he : archQuarticOfMixed (quarticMixedCoeffs f) = quarticArchEmbedding f :=
    archQuarticOfMixed_rational f
  rw [quarticBodyLabel_iff]
  constructor
  · rintro ⟨p,hp,hd,h⟩
    rw [he] at h
    obtain rfl := quarticBodyPair_eq h
    exact ⟨⟨hp,h⟩,hd⟩
  · rintro ⟨⟨hp,h⟩,hd⟩
    exact ⟨_,hp,hd,by rw [he]; exact h⟩

theorem quarticBodyLabel_unique {σ b σ' b' : ArchSectionLabels K} {a : IntegralContent K}
    {Z : ℝ} {hZ : 0 < Z} {g : QuarticArchGroup K} {f : BinaryQuartic K}
    (h : quarticBodyLabel σ b a Z hZ g f) (h' : quarticBodyLabel σ' b' a Z hZ g f) :
    σ = σ' ∧ b = b' := by
  obtain ⟨_,hx⟩ := (quarticBodyLabel_iff ..).mp h
  obtain ⟨_,hy⟩ := (quarticBodyLabel_iff ..).mp h'
  exact (archActualWindow_unique hx hy).2

def quarticBodyArchWeight (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (f : BinaryQuartic K) : ℝ :=
  ∑ σ : ArchSectionLabels K, ∑ b : ArchSectionLabels K,
    if quarticBodyLabel σ b a Z hZ g f then (archSignStabilizer σ : ℝ)⁻¹ else 0

theorem quarticBodyArchWeight_label {σ b : ArchSectionLabels K} {a : IntegralContent K}
    {Z : ℝ} {hZ : 0 < Z} {g : QuarticArchGroup K} {f : BinaryQuartic K}
    (h : quarticBodyLabel σ b a Z hZ g f) :
    quarticBodyArchWeight a Z hZ g f = (archSignStabilizer σ : ℝ)⁻¹ := by
  unfold quarticBodyArchWeight
  rw [Finset.sum_eq_single σ]
  · rw [Finset.sum_eq_single b]
    · exact ite_eq_left h
    · exact fun b' _ hn => ite_eq_right (fun h' => hn (quarticBodyLabel_unique h' h).2)
    · simp
  · exact fun σ' _ hn => Finset.sum_eq_zero fun _ _ => ite_eq_right
      (fun h' => hn (quarticBodyLabel_unique h' h).1)
  · simp

theorem quarticBodyArchWeight_mem (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (f : BinaryQuartic K) :
    quarticBodyArchWeight a Z hZ g f ∈ Icc (0:ℝ) 1 := by
  by_cases h : ∃ σ b, quarticBodyLabel σ b a Z hZ g f
  · obtain ⟨σ,b,h⟩ := h
    rw [quarticBodyArchWeight_label h]
    exact ⟨by positivity,(le_abs_self _).trans (archSignStabilizer_inv_le_one σ)⟩
  · push Not at h
    simp [quarticBodyArchWeight,h]

theorem quarticBodyArchWeight_ne_zero {a : IntegralContent K}
    {Z : ℝ} {hZ : 0 < Z} {g : QuarticArchGroup K} {f : BinaryQuartic K}
    (h : quarticBodyArchWeight a Z hZ g f ≠ 0) :
    ∃ σ b, quarticBodyLabel σ b a Z hZ g f := by
  by_contra! hn
  exact h (by simp [quarticBodyArchWeight,hn])

theorem quarticBodyArchWeight_eq (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (f : BinaryQuartic K) (p : ArchPair K)
    (hp : quarticShellSlice a Z p)
    [∀ v, (archPairCurve p v).IsElliptic]
    (c : ArchSectionIndex (archSignVector (archPairCurve p))) (u : QuarticArchGroup K)
    (hu : u • uniformArchTuple (archPairCurve p) (archQuarticScale K Z)
      (archQuarticScale_pos K hZ) c = quarticArchEmbedding f) :
    ENNReal.ofReal (quarticBodyArchWeight a Z hZ g f) =
      quarticArchWindowWeight (uniformArchTuple (archPairCurve p) (archQuarticScale K Z)
        (archQuarticScale_pos K hZ) c) (quarticArchEmbedding f) g (quarticArchSmallWindow K) := by
  let s := archQuarticScale K Z
  let hs := archQuarticScale_pos K hZ
  let r := uniformArchTuple (archPairCurve p) s hs c
  let σ := archSignVector (archPairCurve p)
  let b := fun v => (c v).val
  rw [quarticArchSmallWindow_weight _ _ (uniformArchTuple_nonsingular _ _ _ c),
      uniformArchTuple_stabilizer]
  by_cases hm : g⁻¹ • quarticArchEmbedding f ∈ quarticArchSmallWindowOrbit r
  · have hh : quarticBodyLabel σ b a Z hZ g f := by
      refine ⟨p,hp,⟨0,trivial⟩,?_⟩
      rw [show archQuarticOfMixed (quarticMixedCoeffs f) = _ from archQuarticOfMixed_rational f]
      exact ⟨c,rfl,rfl,hm⟩
    rw [Set.indicator_of_mem hm,mul_one,quarticBodyArchWeight_label hh,
      ENNReal.ofReal_inv_of_pos]
    · rw [ENNReal.ofReal_natCast]
    · have h : 1 ≤ archSignStabilizer σ := by
        unfold archSignStabilizer
        exact Finset.one_le_prod (fun v _ => by split <;> decide)
      exact_mod_cast h
  · rw [Set.indicator_of_notMem hm,mul_zero]
    suffices h : quarticBodyArchWeight a Z hZ g f = 0 by rw [h,ENNReal.ofReal_zero]
    by_contra hn
    obtain ⟨σ',b',⟨p',hp',_,hw⟩⟩ := quarticBodyArchWeight_ne_zero hn
    rw [show archQuarticOfMixed (quarticMixedCoeffs f) = _ from archQuarticOfMixed_rational f] at hw
    have h₂ := hw
    let : ∀ v, (archPairCurve p' v).IsElliptic := archPairCurve_elliptic p' (fun v => (hp'.1.1 v).2.2)
    obtain ⟨d,_,_,t,ht,he⟩ := hw
    change t • uniformArchTuple (archPairCurve p') s hs d = g⁻¹ • quarticArchEmbedding f at he
    have h₁ : archActualWindow σ b p hp.1.1 s hs u (quarticArchEmbedding f) := by
      refine ⟨c,rfl,rfl,1,?_,?_⟩
      · exact mem_of_mem_nhds quarticArchSmallWindow_mem_nhds
      · change (1 : QuarticArchGroup K) • r = u⁻¹ • quarticArchEmbedding f
        rw [one_smul,←hu,inv_smul_smul]
    have e := (quarticBodyPair_eq h₁).symm.trans (quarticBodyPair_eq h₂)
    subst p'
    have hdc : d = c := by
      funext v
      apply (uniformArchFiber_bijective v (archPairCurve p v) s hs).1
      have eq : (u⁻¹*(g*t)) • uniformArchTuple (archPairCurve p) s hs d =
          uniformArchTuple (archPairCurve p) s hs c := by
        rw [mul_smul,mul_smul,he,smul_inv_smul,←hu,inv_smul_smul]
      exact Quotient.sound ⟨quarticProjectiveRepresentative ((u⁻¹*(g*t)) v).unop,congrFun eq v⟩
    subst d
    exact hm ⟨t,ht,he⟩

end SelmerRank.QuarticPoint
