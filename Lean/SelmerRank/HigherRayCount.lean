import SelmerRank.HigherRayPoints
import SelmerRank.CubicRayBridge

/-! Admissible ideals with a congruence and a real sign condition. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry
variable {K : Type} [Field K] [NumberField K]

def rayHasGenerator (B : IntegralContent K) (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))) (J I : IntegralContent K) :
    Prop := ∃ a : 𝓞 K, Ideal.span {a} = (J*I).val ∧ (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ T

def rayIdealCount (B : IntegralContent K) (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))) (J : IntegralContent K)
    (X : ℝ) : ℕ :=
  Nat.card {I : IntegralContent K // rayHasGenerator B T J I ∧ (I.val.absNorm:ℝ) ≤ X}

def rayAdmissible (B : IntegralContent K) (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))) (J : IntegralContent K)
    (X : ℝ) : Set (IntegralContent K) :=
  {I | rayHasGenerator B T J I ∧ (I.val.absNorm:ℝ) ≤ X}

section UnitAction
variable {B J : IntegralContent K} {T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))} {X : ℝ}

theorem rayPoints_ne_zero {a : 𝓞 K} (ha : a ∈ rayPoints B T J X) : a ≠ 0 := by
  intro he
  have h := fundamentalCone.norm_pos_of_mem ha.2.2.1
  rw [he,map_zero,map_zero] at h
  exact h.false

theorem rayPoints_has_ideal (a : rayPoints B T J X) :
    ∃ I : rayAdmissible B T J X, Ideal.span {a.val} = (J*I.val).val := by
  obtain ⟨I,hI⟩ := Ideal.dvd_span_singleton.mpr a.property.1
  have hn : I ≠ 0 := by
    intro he
    rw [he,mul_zero] at hI
    exact rayPoints_ne_zero a.property (Ideal.span_singleton_eq_bot.mp hI)
  let i : IntegralContent K := ⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩
  have hs : Ideal.span {a.val} = (J*i).val := hI
  refine ⟨⟨i,⟨a.val,hs,a.property.2.1⟩,?_⟩,hs⟩
  have hp : 0 < (J.val.absNorm:ℝ) := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [←span_norm hs]
  exact a.property.2.2.2

variable (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ T →
  (Ideal.Quotient.mk B.val (u.val*a),raySign (embed (u.val*a))) ∈ T)
include hT

theorem rayAdmissible_has_point (I : rayAdmissible B T J X) :
    ∃ a : rayPoints B T J X, Ideal.span {a.val} = (J*I.val).val := by
  obtain ⟨a,ha,hat⟩ := I.property.1
  have hp : mixedEmbedding.norm (embed a) ≠ 0 := by
    rw [norm_embed,ha]
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors _)
  obtain ⟨u,hu⟩ := fundamentalCone.exists_unit_smul_mem hp
  have hs : Ideal.span {u.val*a} = (J*I.val).val :=
    (Ideal.span_singleton_mul_left_unit u.isUnit a).trans ha
  refine ⟨⟨u.val*a,Ideal.dvd_span_singleton.mp ?_,hT u a hat,?_,?_⟩,hs⟩
  · rw [hs]
    exact dvd_mul_right _ _
  · rw [embed_unit_mul]
    exact hu
  · rw [span_norm hs]
    exact mul_le_mul_of_nonneg_right I.property.2 (Nat.cast_nonneg _)

theorem rayTorsion_action (u : Units.torsion K) (a : rayPoints B T J X) :
    u.val.val*a.val ∈ rayPoints B T J X := by
  refine ⟨J.val.mul_mem_left _ a.property.1,hT u.val _ a.property.2.1,?_,?_⟩
  · rw [embed_unit_mul]
    exact (fundamentalCone.unit_smul_mem_iff_mem_torsion a.property.2.2.1 _).mpr u.property
  · rw [embed_unit_mul,mixedEmbedding.norm_unit_smul]
    exact a.property.2.2.2

omit hT in
theorem raySame_span_iff (a b : rayPoints B T J X) :
    Ideal.span {a.val} = Ideal.span {b.val} ↔
      ∃ u : Units.torsion K, u.val.val*a.val = b.val := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
    have hu' : u.val*a.val = b.val := (mul_comm _ _).trans hu
    refine ⟨⟨u,?_⟩,hu'⟩
    rw [← fundamentalCone.unit_smul_mem_iff_mem_torsion a.property.2.2.1,←embed_unit_mul,hu']
    exact b.property.2.2.1
  · rintro ⟨u,hu⟩
    rw [←hu,Ideal.span_singleton_mul_left_unit u.val.isUnit]

end UnitAction

/-- Each rayAdmissible ideal contributes exactly one point for each root of unity. -/
theorem rayIdealCount_mul_torsion (B : IntegralContent K) (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool)))
    (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ T →
      (Ideal.Quotient.mk B.val (u.val*a),raySign (embed (u.val*a))) ∈ T)
    (J : IntegralContent K) (X : ℝ) :
    rayIdealCount B T J X * Units.torsionOrder K = Nat.card (rayPoints B T J X) := by
  choose f hf using fun I : rayAdmissible B T J X => rayAdmissible_has_point hT I
  let F : rayAdmissible B T J X × Units.torsion K → rayPoints B T J X :=
    fun z => ⟨z.2.val.val*(f z.1).val,rayTorsion_action hT z.2 (f z.1)⟩
  have hi : Function.Injective F := by
    rintro ⟨I,u⟩ ⟨I',v⟩ he
    have h' : u.val.val*(f I).val = v.val.val*(f I').val := congrArg Subtype.val he
    have hs := congrArg (fun a : 𝓞 K => Ideal.span {a}) h'
    rw [Ideal.span_singleton_mul_left_unit u.val.isUnit,
      Ideal.span_singleton_mul_left_unit v.val.isUnit,hf,hf] at hs
    have heI : I = I' := Subtype.ext (mul_left_cancel (show J*I.val = J*I'.val from Subtype.ext hs))
    subst I'
    exact Prod.ext rfl (Subtype.ext (Units.ext (mul_right_cancel₀
      (rayPoints_ne_zero (f I).property) h')))
  have hs : Function.Surjective F := by
    intro a
    obtain ⟨I,hI⟩ := rayPoints_has_ideal a
    obtain ⟨u,hu⟩ := (raySame_span_iff (f I) a).mp ((hf I).trans hI.symm)
    exact ⟨(I,u),Subtype.ext hu⟩
  exact (Nat.card_prod _ _).symm.trans (Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩))

/-- Uniform leading term for all inverse ideal representatives prime to the modulus.
The implicit constant may depend on the chosen representative. -/
theorem rayIdealCount_asymptotic (hBW : BarroeroWidmerInput) (B : IntegralContent K)
    (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool)))
    (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ T →
      (Ideal.Quotient.mk B.val (u.val*a),raySign (embed (u.val*a))) ∈ T) :
    ∃ b : ℝ, ∀ J : IntegralContent K, IsCoprime J.val B.val →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |(rayIdealCount B T J X:ℝ)-b*X| ≤ C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  obtain ⟨b,hb⟩ := rayPoints_asymptotic hBW B T
  let t : ℝ := Units.torsionOrder K
  have ht : 0 < t := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  refine ⟨b/t,?_⟩
  intro J h
  obtain ⟨C,hC,hp⟩ := hb J h
  refine ⟨C/t,div_nonneg hC ht.le,?_⟩
  intro X hX
  have h' := hp X hX
  rw [←rayIdealCount_mul_torsion B T hT J X,Nat.cast_mul] at h'
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ht,←abs_of_pos ht,←abs_mul,
    abs_of_pos ht,sub_mul,div_mul_cancel₀ _ ht.ne']
  exact h'


open CubicRayBridge CubicIdealSeries
variable {H G : Type} [CommGroup H] [CommGroup G]

theorem rayClassCount_asymptotic [Finite H] (hBW : BarroeroWidmerInput)
    (R : Finset (FinitePrime K)) (B : IntegralContent K) (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool)))
    (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ T →
      (Ideal.Quotient.mk B.val (u.val*a),raySign (embed (u.val*a))) ∈ T)
    (f : IntegralContent K → H) (g : H →* G) (hg : Function.Surjective g)
    (hj : ∀ j : H, ∃ J : IntegralContent K, IsCoprime J.val B.val ∧
      ∀ I, (Away R I ∧ f I = j) ↔ rayHasGenerator B T J I) :
    ∃ b a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R (g ∘ f) i X : ℝ) - b*X| ≤ C*X^a := by
  let := Fintype.ofFinite H
  choose J hJ he using hj
  have heq (j : H) (X : ℝ) : classCount R f j X = rayIdealCount B T (J j) X := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun I => by rw [←he j I,and_assoc]
  obtain ⟨b,hb⟩ := rayIdealCount_asymptotic hBW B T hT
  choose C hC hbound using fun j => hb (J j) (hJ j)
  let a := 1-(Module.finrank ℚ K:ℝ)⁻¹
  have ha : a < 1 := sub_lt_self _ (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  refine ⟨(CubicRayBridge.fiber g 1).card*b,a,∑ j, C j,ha,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro X hX i
  rw [classCount_sum, Nat.cast_sum,←fiber_card g hg i, mul_assoc,
    ←nsmul_eq_mul,←Finset.sum_const,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum : (∑ j ∈ CubicRayBridge.fiber g i, C j) ≤ ∑ j, C j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hC j)
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (zero_le_one.trans hX) a))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [heq]
  exact hbound j X hX

end SelmerRank.HigherRecord

