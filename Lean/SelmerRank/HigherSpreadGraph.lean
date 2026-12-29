import SelmerRank.HigherGenericLift
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.FunctionField

/-! Extend the generic graph morphism on an integral test scheme from
its local extensions at every stalk. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]

def genericMap (T : Scheme.{0}) [AlgebraicGeometry.IsIntegral T] :
    fieldBase T.functionField ⟶ T := T.fromSpecStalk (genericPoint T)

theorem generic_map_dominant (T : Scheme.{0}) [AlgebraicGeometry.IsIntegral T] :
    IsDominant (genericMap T) := by
  rw [isDominant_iff,denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  refine (genericPoint_spec T).def.ge.trans (closure_mono (Set.singleton_subset_iff.mpr ?_))
  exact ⟨IsLocalRing.closedPoint _,Scheme.fromSpecStalk_closedPoint⟩

def stalkGeneric (t : T) : fieldBase T.functionField ⟶ Spec (T.presheaf.stalk t) :=
  Spec.map (CommRingCat.ofHom (algebraMap (T.presheaf.stalk t) T.functionField))

theorem stalk_generic_base (t : T) : stalkGeneric t ≫ T.fromSpecStalk t = genericMap T :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes t)

theorem stalk_generic_open (t : T) (U : T.Opens) (ht : t ∈ U) :
    (stalkGeneric t ≫ U.fromSpecStalkOfMem t ht) ≫ U.ι = genericMap T := by
  rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,stalk_generic_base]


theorem generic_extension {Y S : Scheme.{0}} (π : T ⟶ S) (q : Y ⟶ S)
    [IsSeparated q] [LocallyOfFiniteType q] (g : fieldBase T.functionField ⟶ Y)
    (h : ∀ t : T, ∃ f : Spec (T.presheaf.stalk t) ⟶ Y,
      f ≫ q = T.fromSpecStalk t ≫ π ∧ stalkGeneric t ≫ f = g) :
    ∃! f : T ⟶ Y, f ≫ q = π ∧ genericMap T ≫ f = g := by
  choose f hf hg using h
  choose U ht a ha hb using fun t => spread_out_of_isGermInjective' π q (f t) (hf t)
  let cover : T.OpenCover := {
    I₀ := T
    X := fun t => (U t).toScheme
    f := fun t => (U t).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun t => ⟨t,⟨t,ht t⟩,rfl⟩,fun _ => inferInstance⟩ }
  let u (t : T) := stalkGeneric t ≫ (U t).fromSpecStalkOfMem t (ht t)
  have hu (t : T) : u t ≫ (U t).ι = genericMap T := stalk_generic_open _ _ _
  have he (t : T) : u t ≫ a t = g := by
    rw [Category.assoc,←ha,hg]
  let : IsDominant (genericMap T) := generic_map_dominant T
  have hc (i j : T) : pullback.fst (U i).ι (U j).ι ≫ a i =
      pullback.snd (U i).ι (U j).ι ≫ a j := by
    let k := pullback.lift (u i) (u j) ((hu i).trans (hu j).symm)
    let p := pullback.fst (U i).ι (U j).ι
    let : IsReduced (pullback (U i).ι (U j).ι) := isReduced_of_isOpenImmersion (p ≫ (U i).ι)
    let : IsDominant (k ≫ p ≫ (U i).ι) := by
      rw [←Category.assoc,pullback.lift_fst,hu]
      exact generic_map_dominant T
    let : IsDominant k := IsDominant.of_comp_of_isOpenImmersion _ (p ≫ (U i).ι)
    apply ext_of_isDominant_of_isSeparated q _ k
    · rw [←Category.assoc,←Category.assoc,pullback.lift_fst,pullback.lift_snd,he,he]
    · rw [Category.assoc,Category.assoc,hb,hb,←Category.assoc,←Category.assoc,pullback.condition]
  let b := cover.glueMorphisms a hc
  have hb' (i : T) : (U i).ι ≫ b = a i := cover.ι_glueMorphisms a hc i
  have hq : b ≫ q = π := cover.hom_ext _ _ fun i => by
    change (U i).ι ≫ b ≫ q = _
    rw [←Category.assoc,hb',hb]
  have hgen : genericMap T ≫ b = g := by
    rw [← hu (genericPoint T),Category.assoc,hb',he]
  exact ⟨b,⟨hq,hgen⟩,fun c h' => ext_of_isDominant_of_isSeparated q
    (h'.1.trans hq.symm) (genericMap T) (h'.2.trans hgen.symm)⟩


variable {n : ℕ} [CharZero T.functionField]

def LocalPrincipalTuple (x : Fin n → T.functionField) (t : T) : Prop :=
  ∃ a b : Fin n → T.presheaf.stalk t,
    (∀ i, algebraMap (T.presheaf.stalk t) T.functionField (b i) ≠ 0) ∧
    (∀ i, IsUnit (a i) ∨ IsUnit (b i)) ∧ principalDirections a b ∧
    x = fun i => algebraMap (T.presheaf.stalk t) T.functionField (a i) /
      algebraMap (T.presheaf.stalk t) T.functionField (b i)

theorem principal_graph_extension (π : T ⟶ rationalBase) (x : Fin n → T.functionField)
    (h : ∀ t : T, LocalPrincipalTuple x t) (j : Index n) (hj : affine x j ≠ 0) :
    ∃! f : T ⟶ scheme n, f ≫ toSpec n = π ∧
      genericMap T ≫ f ≫ embedding n = projectiveValue (affine x) j hj := by
  let : IsProper (toSpec n) := proper n
  let : IsClosedImmersion (embedding n) := closedImmersion n
  let : IsDominant (genericMap T) := generic_map_dominant T
  have hloc (t : T) : ∃ f : Spec (T.presheaf.stalk t) ⟶ scheme n,
      f ≫ toSpec n = T.fromSpecStalk t ≫ π ∧
      (stalkGeneric t ≫ f) ≫ embedding n = projectiveValue (affine x) j hj := by
    let φ := algebraMap (T.presheaf.stalk t) T.functionField
    have hφ : Function.Injective φ := IsFractionRing.injective _ _
    let : Algebra ℚ (T.presheaf.stalk t) := (Spec.preimage (T.fromSpecStalk t ≫ π)).hom.toAlgebra
    obtain ⟨a,b,hb,hu,hp,he⟩ := h t
    obtain ⟨_,f,⟨hf,hg⟩,_⟩ := principal_graph_lift φ hφ a b hb hu hp
    refine ⟨f,?_,?_⟩
    · apply Spec.preimage_injective
      exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
    · rw [Category.assoc]
      subst x
      exact hg j hj
  let t := genericPoint T
  obtain ⟨f,_,hf⟩ := hloc t
  have hl (s : T) : ∃ a : Spec (T.presheaf.stalk s) ⟶ scheme n,
      a ≫ toSpec n = T.fromSpecStalk s ≫ π ∧ stalkGeneric s ≫ a = stalkGeneric t ≫ f := by
    obtain ⟨a,ha,he⟩ := hloc s
    exact ⟨a,ha,(cancel_mono (embedding n)).mp (he.trans hf.symm)⟩
  obtain ⟨g,⟨hg,he⟩,_⟩ := generic_extension π (toSpec n) _ hl
  refine ⟨g,⟨hg,?_⟩,fun c hc => ?_⟩
  · rw [←Category.assoc,he,hf]
  · apply ext_of_isDominant_of_isSeparated (toSpec n) (hc.1.trans hg.symm) (genericMap T)
    rw [←cancel_mono (embedding n),Category.assoc,hc.2,he,hf]

end SelmerRank.HigherRecord
