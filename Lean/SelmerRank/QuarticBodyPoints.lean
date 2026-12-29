import SelmerRank.QuarticBodyArithmetic

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
  (q : QuarticAdelicClass K) (g : QuarticArchGroup K)

theorem quarticBodyPoints_finite :
    {x : QuarticBodyPoint q | ∃ σ b, quarticBodyLabel σ b a Z hZ g x.val}.Finite := by
  let Ω := fun _ : (ℝ × ArchPair K) × ℝ => True
  let U := fun σ b => quarticShellWindow Ω σ b a Z hZ g 0
  let L : Set (ArchQuarticMixed K) := quarticCoefficientLattice q
  have hf (σ b) : (U σ b ∩ L).Finite := by
    unfold L
    rw [←quarticCoefficientBasis_span]
    exact ZSpan.setFinite_inter (quarticCoefficientBasis q)
      (quarticShellWindow_bounded Ω σ b a Z hZ g 0)
  have hu := Set.finite_iUnion (fun σ => Set.finite_iUnion (hf σ))
  let f := fun x : QuarticBodyPoint q => quarticMixedCoeffs x.val
  have hi : Function.Injective f := quarticMixedCoeffs_injective.comp Subtype.val_injective
  apply (hu.preimage hi.injOn).subset
  rintro x ⟨σ,b,h⟩
  exact Set.mem_iUnion.mpr ⟨σ,Set.mem_iUnion.mpr ⟨b,h,
    (quarticCoefficientLattice_mem q _).mpr ⟨x.val,x.property,rfl⟩⟩⟩

def quarticBodyPoints : Finset (QuarticBodyPoint q) := (quarticBodyPoints_finite a Z hZ q g).toFinset

theorem quarticBodyPoints_mem (x : QuarticBodyPoint q) :
    x ∈ quarticBodyPoints a Z hZ q g ↔ ∃ σ b, quarticBodyLabel σ b a Z hZ g x.val :=
  Set.Finite.mem_toFinset _

theorem quarticBodyPoints_regular (x : QuarticBodyPoint q) (hx : x ∈ quarticBodyPoints a Z hZ q g) :
    x.val.nonsingular := by
  obtain ⟨σ,b,h⟩ := (quarticBodyPoints_mem ..).mp hx
  have h' : quarticBodyArchWeight a Z hZ g x.val ≠ 0 := by
    rw [quarticBodyArchWeight_label h]
    have hpos : 1 ≤ archSignStabilizer σ := by
      unfold archSignStabilizer
      exact Finset.one_le_prod (fun v _ => by split <;> decide)
    positivity
  exact (quarticBodyArchWeight_support h').2.1

theorem quarticBodyTally_finite (T : Finset (Pair K)) (U : Pair K → ℝ) :
    quarticBodyTally a Z hZ q g T U =
      ∑ x ∈ quarticBodyPoints a Z hZ q g, quarticBodyTerm a Z hZ q g T U x := by
  apply tsum_eq_sum
  intro x hx
  have h : quarticBodyArchWeight a Z hZ g x.val = 0 :=
    by_contra fun hn => hx ((quarticBodyPoints_mem ..).mpr (quarticBodyArchWeight_ne_zero hn))
  rw [quarticBodyTerm,h,ENNReal.ofReal_zero,mul_zero,mul_zero]

def quarticBodySum (w : QuarticBodyPoint q → ℝ) : ℝ :=
  ∑ x ∈ quarticBodyPoints a Z hZ q g, quarticBodyArchWeight a Z hZ g x.val * w x

theorem quarticBodyTally_real (hC : LocalConductorInput K) (X : ℝ) (U : IsoClass K → ℝ) :
    (quarticBodyTally a Z hZ q g (quarticBodySample hC a X Z) (U ∘ pairClass)).toReal -
      (quarticBodyTally a Z hZ q g (quarticBodySample hC a X Z) ((-U) ∘ pairClass)).toReal =
        quarticBodySum a Z hZ q g (fun x =>
          quarticFullVectorWeight a (quarticBodyVector q x) * quarticBodyFactor hC X U x.val) := by
  have h (V : IsoClass K → ℝ) :
      (quarticBodyTally a Z hZ q g (quarticBodySample hC a X Z) (V ∘ pairClass)).toReal =
        ∑ x ∈ quarticBodyPoints a Z hZ q g,
          max (quarticBodyFactor hC X V x.val) 0 *
            (quarticFullVectorWeight a (quarticBodyVector q x) * quarticBodyArchWeight a Z hZ g x.val) := by
    rw [quarticBodyTally_finite]
    simp_rw [quarticBodyTerm_sample]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (quarticBodyVector_weight_mem q x a
        (quarticBodyPoints_regular a Z hZ q g x hx)).1,
      ENNReal.toReal_ofReal (quarticBodyArchWeight_mem a Z hZ g x.val).1,ENNReal.toReal_ofReal']
  rw [h,h,←Finset.sum_sub_distrib,quarticBodySum]
  apply Finset.sum_congr rfl
  intro x _
  have hn : quarticBodyFactor hC X (-U) x.val = -quarticBodyFactor hC X U x.val := by
    unfold quarticBodyFactor
    dsimp only
    split_ifs <;> simp
  rw [hn,←sub_mul]
  rcases le_total 0 (quarticBodyFactor hC X U x.val) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    ring

def quarticBodyResidue (S : Finset (FinitePrime K)) (n : S → ℕ) (x : QuarticBodyPoint q) :
    TwistedResidueTuple S n 5 :=
  twistedGlobalResidue (quarticNormalizedVectorChange q) S n (quarticNormalizedTwistedEquiv q x)

variable {P D : Type} (Ω : (P × ArchPair K) × D → Prop) (t : P)
  (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n 5)

theorem quarticBodyResidue_card (σ b : ArchSectionLabels K) :
    Nat.card (quarticResidueArchPointSet q S n r (quarticShellWindow Ω σ b a Z hZ g t)) =
      ((quarticBodyPoints a Z hZ q g).filter (fun x => quarticBodyLabel σ b a Z hZ g x.val ∧
        quarticBodyResidue q S n x = r ∧ ∃ d, Ω ((t,quarticBodyPair x.val),d))).card := by
  rw [Nat.card_coe_set_eq,←Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun x _ => x.val)
  · intro x hx
    obtain ⟨_,hl,hr,hd⟩ := Finset.mem_filter.mp hx
    exact ⟨x.property,hr,(quarticShellWindow_rational ..).mpr ⟨hl,hd⟩⟩
  · exact fun x y _ _ he => Subtype.ext he
  · rintro f ⟨hf,hr,h⟩
    obtain ⟨hl,hd⟩ := (quarticShellWindow_rational ..).mp h
    exact ⟨⟨f,hf⟩,Finset.mem_filter.mpr
      ⟨(quarticBodyPoints_mem ..).mpr ⟨σ,b,hl⟩,hl,hr,hd⟩,rfl⟩

theorem quarticBodyResidue_sum (w : ℝ) :
    quarticBodySum a Z hZ q g (fun x => if quarticBodyResidue q S n x = r ∧
      ∃ d, Ω ((t,quarticBodyPair x.val),d) then w else 0) =
      ∑ σ : ArchSectionLabels K, ∑ b : ArchSectionLabels K, w * (archSignStabilizer σ : ℝ)⁻¹ *
        (Nat.card (quarticResidueArchPointSet q S n r (quarticShellWindow Ω σ b a Z hZ g t)) : ℝ) := by
  unfold quarticBodySum quarticBodyArchWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [quarticBodyResidue_card,←Finset.sum_boole,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> grind

end SelmerRank.QuarticPoint
