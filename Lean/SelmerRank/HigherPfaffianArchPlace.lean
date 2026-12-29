import SelmerRank.HigherPfaffianArchClass
import SelmerRank.HigherPfaffianSoluble
import SelmerRank.HigherQuadricArchPlace

/-! Compare an archimedean completion with the real or complex field
used by the sections, retaining the stabilizer lower bound. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open MulAction NumberField NumberField.InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup HigherLocalModels HigherWeilNormalized QuarticPoint QuarticArchChart
attribute [local instance] PfaffianAdelicAction.action
variable {F E : Type} [Field F] [Field E]

theorem pfaffian_lift_identity (g : GroupFive F) : liftGroup (RingHom.id F) g = g := by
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

theorem pfaffian_lift_inverse (e : F ≃+* E) (g : GroupFive E) :
    liftGroup e.toRingHom (liftGroup e.symm.toRingHom g) = g := by
  rw [pfaffian_lift_comp,show e.toRingHom.comp e.symm.toRingHom = RingHom.id E from
    RingHom.ext (fun x => e.apply_symm_apply x),pfaffian_lift_identity]

theorem pfaffian_place_transfer [CharZero F] [CharZero E] (e : F ≃+* E) (x : Fin 50 → F) (r : Fin 50 → E)
    (h : ∃ g : GroupFive E, g • r = e ∘ x) :
    Nat.card (stabilizer (GroupFive E) r) = Nat.card (stabilizer (GroupFive F) (e.symm ∘ r)) ∧
      ∃ g : GroupFive F, g • (e.symm ∘ r) = x := by
  let s : stabilizer (GroupFive E) r ≃ stabilizer (GroupFive F) (e.symm ∘ r) := {
    toFun := fun g => ⟨liftGroup e.symm.toRingHom g.val,by
      exact (PfaffianAdelicAction.smul_map e.symm.toRingHom g.val r).symm.trans (congrArg _ g.property)⟩
    invFun := fun g => ⟨liftGroup e.toRingHom g.val,by
      have h₀ := PfaffianAdelicAction.smul_map e.toRingHom g.val (e.symm ∘ r)
      rw [g.property,show e.toRingHom ∘ (e.symm ∘ r) = r from funext fun i => e.apply_symm_apply _] at h₀
      exact h₀.symm⟩
    left_inv := fun g => Subtype.ext (pfaffian_lift_inverse e g.val)
    right_inv := fun g => Subtype.ext (pfaffian_lift_inverse e.symm g.val) }
  obtain ⟨g,hg⟩ := h
  refine ⟨Nat.card_congr s,liftGroup e.symm.toRingHom g,?_⟩
  refine (PfaffianAdelicAction.smul_map e.symm.toRingHom g r).symm.trans ?_
  rw [hg]
  exact funext fun i => e.symm_apply_apply _

theorem pfaffian_soluble_map (e : F ≃+* E) (x : Fin 50 → F) (h : solubleFive x) :
    solubleFive (e ∘ x) := by
  obtain ⟨v,hv,hp⟩ := h
  exact ⟨e ∘ v,fun he => hv (funext fun i => e.injective ((congrFun he i).trans (map_zero e).symm)),
    (pfaffian_point_map e.toRingHom x v).mpr hp⟩

variable {K : Type} [Field K] [NumberField K]
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  QuarticArchChart.completionCharZero

include hInv hB in
theorem pfaffian_arch_place (p : ArchPair K) (v : InfinitePlace K)
    (x : Fin 50 → v.Completion) (hx : invFive hD N₀ x = mixedPair p v)
    (hr : regular (mixedPair p v)) (hs : solubleFive x) :
    let r := sectionAt (sectionsFive K) p v
    5^v.mult ≤ Nat.card (stabilizer (GroupFive v.Completion) r) ∧
      ∃ g : GroupFive v.Completion, g • r = x := by
  by_cases hv : v.IsReal
  · let w : RealPlaces K := ⟨v,hv⟩
    let e := Completion.ringEquivRealOfIsReal hv
    let z : Fin 2 → ℝ := ![p.1.1 w,p.2.1 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    have hi : invFive hD N₀ (e ∘ x) = z := (invariant_five_map hD N₀ e.toRingHom x).trans
      ((congrArg (fun f => e ∘ f) hx).trans hz)
    have hc : regular z := by
      rw [←hz]
      unfold regular
      simp only [Function.comp_apply,←map_pow,←map_ofNat e,←map_mul,←map_add]
      exact (map_ne_zero e).mpr hr
    obtain ⟨hb,hg⟩ := pfaffian_real_arch hInv hD N₀ hB z hc _ hi (pfaffian_soluble_map e x hs)
    dsimp only
    simp only [sectionAt,dite_eq_left hv,sectionsFive,hv.mult_eq_one,pow_one]
    obtain ⟨he,hg'⟩ := pfaffian_place_transfer e x _ hg
    exact ⟨hb.trans_eq he,hg'⟩
  · let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    let e := Completion.ringEquivComplexOfIsComplex w.property
    let z : Fin 2 → ℂ := ![p.1.2 w,p.2.2 w]
    have hz : e ∘ mixedPair p v = z := by
      funext j
      fin_cases j <;> simp [e,z,w,mixedPair,archCompletionOfMixed,hv]
    have hi : invFive hD N₀ (e ∘ x) = z := (invariant_five_map hD N₀ e.toRingHom x).trans
      ((congrArg (fun f => e ∘ f) hx).trans hz)
    have hc : regular z := by
      rw [←hz]
      unfold regular
      simp only [Function.comp_apply,←map_pow,←map_ofNat e,←map_mul,←map_add]
      exact (map_ne_zero e).mpr hr
    obtain ⟨hb,hg⟩ := pfaffian_complex_arch hInv hD N₀ hB z hc _ hi (pfaffian_soluble_map e x hs)
    dsimp only
    simp only [sectionAt,dite_eq_right hv,sectionsFive,show v.mult = 2 from w.property.mult_eq_two]
    obtain ⟨he,hg'⟩ := pfaffian_place_transfer e x _ hg
    exact ⟨hb.trans_eq he,hg'⟩

include hInv hB in
theorem pfaffian_arch_representative (p : Pair K) (x : Fin 50 → K)
    (hx : invFive hD N₀ x 0 = p.val.1 ∧ invFive hD N₀ x 1 = p.val.2)
    (hs : ∀ v, solubleFive (embed x v)) :
    let r := sectionAt (sectionsFive K) (archPairOf p)
    (5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) r)) ∧
      ∃ g : PfaffianWeilBeta.Arch K, g • r = embed x := by
  let a := archPairOf p
  have he (v : InfinitePlace K) : invFive hD N₀ (embed x v) = mixedPair a v := by
    rw [show embed x v = algebraMap K v.Completion ∘ x from rfl,invariant_five_map]
    funext i
    fin_cases i <;> simp [a,archPairOf,mixedPair,hx.1,hx.2,archCompletionOfMixed_rational]
  have hp (v : InfinitePlace K) : regular (mixedPair a v) := by
    rw [←he v,show embed x v = algebraMap K v.Completion ∘ x from rfl,invariant_five_map]
    have h := (map_ne_zero (algebraMap K v.Completion)).mpr (show regular (invFive hD N₀ x) from by
      rw [regular,hx.1,hx.2]; exact p.property)
    unfold regular at h ⊢
    rw [map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at h
    exact h
  let r := sectionAt (sectionsFive K) a
  have h (v : InfinitePlace K) := pfaffian_arch_place hInv hD N₀ hB a v (embed x v) (he v) (hp v) (hs v)
  refine ⟨?_,fun v => (h v).2.choose,funext fun v => (h v).2.choose_spec⟩
  change 5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) r)
  rw [Nat.card_congr (archStabilizers r),Nat.card_pi,
    ←InfinitePlace.sum_mult_eq (K:=K),←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun v _ => (h v).1)

end SelmerRank.HigherSiegel
