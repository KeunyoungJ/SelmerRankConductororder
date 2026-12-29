import SelmerRank.HigherQuadricArchClass
import SelmerRank.HigherFixedPoint

/-! Compare an archimedean completion with the real or complex field
used by the sections, retaining the stabilizer lower bound. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open MulAction NumberField NumberField.InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherLocalModels HigherWeilNormalized QuarticPoint QuarticArchChart
attribute [local instance] QuadricAdelicAction.action
variable {F E : Type} [Field F] [Field E]

theorem quadric_lift_identity (g : GroupFour F) : liftGroup (RingHom.id F) g = g := by
  obtain ⟨a,rfl⟩ := project_surjective g
  apply congrArg project
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    ext i j
    rfl
  · apply Units.ext
    ext i j
    rfl

theorem quadric_lift_inverse (e : F ≃+* E) (g : GroupFour E) :
    liftGroup e.toRingHom (liftGroup e.symm.toRingHom g) = g := by
  rw [quadric_lift_comp,show e.toRingHom.comp e.symm.toRingHom = RingHom.id E from
    RingHom.ext (fun x => e.apply_symm_apply x),quadric_lift_identity]

theorem quadric_place_transfer [CharZero F] [CharZero E] (e : F ≃+* E) (x : Fin 20 → F) (r : Fin 20 → E)
    (h : ∃ g : GroupFour E, g • r = e ∘ x) :
    Nat.card (stabilizer (GroupFour E) r) = Nat.card (stabilizer (GroupFour F) (e.symm ∘ r)) ∧
      ∃ g : GroupFour F, g • (e.symm ∘ r) = x := by
  let s : stabilizer (GroupFour E) r ≃ stabilizer (GroupFour F) (e.symm ∘ r) := {
    toFun := fun g => ⟨liftGroup e.symm.toRingHom g.val,by
      exact (QuadricAdelicAction.smul_map e.symm.toRingHom g.val r).symm.trans (congrArg _ g.property)⟩
    invFun := fun g => ⟨liftGroup e.toRingHom g.val,by
      have h₀ := QuadricAdelicAction.smul_map e.toRingHom g.val (e.symm ∘ r)
      rw [g.property,show e.toRingHom ∘ (e.symm ∘ r) = r from funext fun i => e.apply_symm_apply _] at h₀
      exact h₀.symm⟩
    left_inv := fun g => Subtype.ext (quadric_lift_inverse e g.val)
    right_inv := fun g => Subtype.ext (quadric_lift_inverse e.symm g.val) }
  obtain ⟨g,hg⟩ := h
  refine ⟨Nat.card_congr s,liftGroup e.symm.toRingHom g,?_⟩
  refine (QuadricAdelicAction.smul_map e.symm.toRingHom g r).symm.trans ?_
  rw [hg]
  exact funext fun i => e.symm_apply_apply _

theorem quadric_soluble_map (e : F ≃+* E) (x : Fin 20 → F) (h : solubleFour x) :
    solubleFour (e ∘ x) := by
  obtain ⟨v,hv,hp⟩ := h
  exact ⟨e ∘ v,fun he => hv (funext fun i => e.injective ((congrFun he i).trans (map_zero e).symm)),
    (quadric_point_map e.toRingHom x v).mpr hp⟩

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem arch_label_one (v : InfinitePlace K) (σ : Bool) (h : ¬v.IsReal ∨ σ ≠ true) :
    Nat.card {b : Bool // archLabelAllowed v σ b} = 1 := by
  let u : {b : Bool // archLabelAllowed v σ b} := ⟨false,by simp [archLabelAllowed]⟩
  let : Unique {b : Bool // archLabelAllowed v σ b} := ⟨⟨u⟩,fun x => Subtype.ext (by
    have hx := x.property
    change x.val = false
    by_cases hv : v.IsReal
    · rw [archLabelAllowed,ite_eq_left hv] at hx
      exact Bool.eq_false_iff.mpr (fun e => h.resolve_left (not_not.mpr hv) (hx e))
    · rw [archLabelAllowed,ite_eq_right hv] at hx
      exact hx)⟩
  exact Nat.card_unique

omit [NumberField K] in
theorem arch_label_two_le (v : InfinitePlace K) (σ : Bool) :
    Nat.card {b : Bool // archLabelAllowed v σ b} ≤ 2 := by
  have h := Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=archLabelAllowed v σ))
  rw [Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at h
  exact h

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  QuarticArchChart.completionCharZero

theorem quadric_arch_place (p : ArchPair K) (σ : ArchSectionLabels K) (hp : mixedPair p ∈ tupleBase σ)
    (v : InfinitePlace K) (x : Fin 20 → v.Completion) (hx : invFour x = mixedPair p v)
    (h : solubleFour x) :
    ∃ b : {b : Bool // archLabelAllowed v (σ v) b},
      ∀ u : ArchSectionIndex σ, u v = b →
        let r := sectionAt (sectionsFour σ u) p v
        Nat.card {b : Bool // archLabelAllowed v (σ v) b} * 4^v.mult ≤
          Nat.card (stabilizer (GroupFour v.Completion) r) ∧
          ∃ g : GroupFour v.Completion, g • r = x := by
  have hc := hp v (Set.mem_univ _)
  change mixedPair p v ∈ placeBase v (σ v) at hc
  by_cases hv : v.IsReal
  · let w : RealPlaces K := ⟨v,hv⟩
    let e := Completion.ringEquivRealOfIsReal hv
    let z : Fin 2 → ℝ := ![p.1.1 w,p.2.1 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    rw [base_real _ hv] at hc
    change e ∘ mixedPair p v ∈ realBase (σ v) at hc
    rw [hz] at hc
    have hs := quadric_soluble_map e x h
    have hi : invFour (e ∘ x) = z := (HigherRecord.invariant_four_map e.toRingHom x).trans
      ((congrArg (fun f => e ∘ f) hx).trans hz)
    by_cases ht : σ v = true
    · have h₁ := of_decide_eq_true (hc.2.trans ht)
      obtain ⟨b,hb,hg⟩ := quadric_real_positive z hc.1 h₁ _ hi hs
      refine ⟨⟨b,by simp [archLabelAllowed,hv,ht]⟩,fun u hu => ?_⟩
      dsimp only
      simp only [sectionAt,dite_eq_left hv,sectionsFour,ht,ite_true,hu,hv.mult_eq_one]
      obtain ⟨he,hg'⟩ := quadric_place_transfer e x _ hg
      refine ⟨le_trans ?_ (hb.trans_eq he),hg'⟩
      simpa using Nat.mul_le_mul_right 4 (arch_label_two_le v true)
    · have h₁ : ¬threeReal (z 0) (z 1) := fun h₁ => ht (hc.2.symm.trans (decide_eq_true h₁))
      obtain ⟨hb,hg⟩ := quadric_real_negative z hc.1 h₁ _ hi hs
      refine ⟨⟨false,by simp [archLabelAllowed]⟩,fun u _ => ?_⟩
      dsimp only
      simp only [sectionAt,dite_eq_left hv,sectionsFour,ite_eq_right ht,hv.mult_eq_one,arch_label_one v _ (Or.inr ht),
        one_mul,pow_one]
      obtain ⟨he,hg'⟩ := quadric_place_transfer e x _ hg
      exact ⟨hb.trans_eq he,hg'⟩
  · let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    let e := Completion.ringEquivComplexOfIsComplex w.property
    let z : Fin 2 → ℂ := ![p.1.2 w,p.2.2 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    rw [base_complex _ w.property] at hc
    change e ∘ mixedPair p v ∈ complexBase (σ v) at hc
    rw [hz] at hc
    have hi : invFour (e ∘ x) = z := (HigherRecord.invariant_four_map e.toRingHom x).trans
      ((congrArg (fun f => e ∘ f) hx).trans hz)
    obtain ⟨hb,hg⟩ := quadric_complex_arch z hc.1 ⟨e ∘ x,hi,quadric_soluble_map e x h⟩
    refine ⟨⟨false,by simp [archLabelAllowed]⟩,fun u _ => ?_⟩
    dsimp only
    simp only [sectionAt,dite_eq_right hv,sectionsFour,show v.mult = 2 from w.property.mult_eq_two,arch_label_one v _ (Or.inl hv),
      one_mul]
    obtain ⟨he,hg'⟩ := quadric_place_transfer e x _ hg
    exact ⟨hb.trans_eq he,hg'⟩

def archStabilizers {ι : Type} {G X : ι → Type} [∀ v, Group (G v)] [∀ v, MulAction (G v) (X v)]
    (r : ∀ v, X v) :
    stabilizer (∀ v, G v) r ≃ (∀ v, stabilizer (G v) (r v)) where
  toFun s v := ⟨s.val v,congrFun s.property v⟩
  invFun t := ⟨fun v => (t v).val,funext fun v => (t v).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem quadric_arch_representative (p : Pair K) (x : Fin 20 → K)
    (hx : invFour x 0 = p.val.1 ∧ invFour x 1 = p.val.2)
    (hs : ∀ v, solubleFour (embed x v)) :
    ∃ s : BranchFour K, mixedPair (archPairOf p) ∈ tupleBase s.1 ∧
      let r := sectionAt (sectionsFour s.1 s.2) (archPairOf p)
      (branchCount s.1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) r)) ∧
        ∃ g : QuadricWeilBeta.Arch K, g • r = embed x := by
  let a := archPairOf p
  let σ := tupleLabel (mixedPair a)
  have he (v : InfinitePlace K) : invFour (embed x v) = mixedPair a v := by
    rw [show embed x v = algebraMap K v.Completion ∘ x from rfl,HigherRecord.invariant_four_map]
    funext i
    fin_cases i <;> simp [a,archPairOf,mixedPair,hx.1,hx.2,archCompletionOfMixed_rational]
  have hp : mixedPair a ∈ tupleBase σ := by
    rw [tupleBase_iff]
    refine ⟨fun v => ?_,rfl⟩
    rw [←he v]
    change regular (invFour (embed x v))
    rw [show embed x v = algebraMap K v.Completion ∘ x from rfl,HigherRecord.invariant_four_map]
    have h := (map_ne_zero (algebraMap K v.Completion)).mpr (show regular (invFour x) from by
      rw [regular,hx.1,hx.2]; exact p.property)
    unfold regular at h ⊢
    rw [map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at h
    exact h
  choose b hb using fun v => quadric_arch_place a σ hp v (embed x v) (he v) (hs v)
  let r := sectionAt (sectionsFour σ b) a
  have h (v : InfinitePlace K) := hb v b rfl
  refine ⟨⟨σ,b⟩,hp,?_,fun v => (h v).2.choose,funext fun v => (h v).2.choose_spec⟩
  change branchCount σ ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) r)
  rw [Nat.card_congr (archStabilizers r),Nat.card_pi,branchCount,Nat.card_pi,
    ←InfinitePlace.sum_mult_eq (K:=K),←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun v _ => (h v).1)

end SelmerRank.HigherSiegel
