import SelmerRank.CubicSplit
import SelmerRank.CubicSolubleOrbit

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank.CubicPoint
open CubicDescent CubicRational
variable {K : Type} [Field K] [NumberField K] (v₀ : FinitePrime K)
    (hInv : FisherCubicDiscriminantInvariant v₀) (p : Pair K)

def cubicSolubleEmbedding : CubicSolubleOrbits p ↪ TorsionH1 (shortCurve p) 3 :=
  normalizedEmbedding v₀ hInv p _ (fun _ hf => ⟨hf.choose,hf.choose_spec.1⟩)

theorem cubicSolubleEmbedding_mk (f : CubicSolubleFiber p) :
    cubicSolubleEmbedding v₀ hInv p (Quotient.mk _ f) =
      orbitClass (shortCurve p) (normalizedTransport v₀ hInv p f.val
        ⟨f.property.choose,f.property.choose_spec.1⟩) := rfl

theorem cubicSolubleEmbedding_local (o : CubicSolubleOrbits p) :
    cubicSolubleEmbedding v₀ hInv p o ∈ selmerSubgroup (shortCurve p) 3 := by
  induction o using Quotient.inductionOn with
  | _ f =>
    rw [cubicSolubleEmbedding_mk]
    let t := normalizedTransport v₀ hInv p f.val ⟨f.property.choose,f.property.choose_spec.1⟩
    have hlocal {M : Type} [Field M] [Algebra K M] [CharZero M]
        (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure M)
        (h : (baseChange (algebraMap K M) f.val).HasPoint) :
        localKummerImage (shortCurve p) i (orbitClass (shortCurve p) t) := by
      let d := CubicKummer.division ((shortCurve p)⁄M)
      exact (localKummerImage_iff _ t i d).mpr
        ((CubicKummer.orbitClass_mem_iff _ v₀ hInv _ d).mpr h)
    constructor
    · intro v
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact hlocal (finitePlaceEmbedding v) (f.property.choose_spec.2 v)
    · intro v
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact hlocal (infinitePlaceEmbedding v) (TernaryCubic.hasPoint_arch v _)

def cubicSelmerEmbedding : CubicSolubleOrbits p ↪ SelmerClasses (shortCurve p) 3 where
  toFun o := ⟨cubicSolubleEmbedding v₀ hInv p o,cubicSolubleEmbedding_local v₀ hInv p o⟩
  inj' := fun _ _ h => (cubicSolubleEmbedding v₀ hInv p).injective (congrArg Subtype.val h)

theorem cubicSelmerEmbedding_zero (o : CubicSolubleOrbits p) :
    cubicSelmerEmbedding v₀ hInv p o = 0 ↔ o.out.val.SectionEquivalent := by
  have he : cubicSelmerEmbedding v₀ hInv p o = 0 ↔ cubicSolubleEmbedding v₀ hInv p o = 0 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [he]
  conv_lhs => rw [←Quotient.out_eq o,cubicSolubleEmbedding_mk]
  exact CubicKummer.orbitClass_zero_iff _ v₀ hInv _

theorem cubicSelmerEmbedding_image (c : TorsionCocycle (shortCurve p) 3)
    (hc : cocycleClass c ∈ selmerSubgroup (shortCurve p) 3) :
    (⟨cocycleClass c,hc⟩ : SelmerClasses (shortCurve p) 3) ∈ Set.range (cubicSelmerEmbedding v₀ hInv p) ↔
      Split (shortCurve p) c := by
  rw [←soluble_image_iff_split v₀ hInv p c hc]
  constructor
  · rintro ⟨o,ho⟩
    rw [←Quotient.out_eq o] at ho
    have he : cubicSolubleEmbedding v₀ hInv p (Quotient.mk _ o.out) = cocycleClass c :=
      congrArg Subtype.val ho
    rw [cubicSolubleEmbedding_mk] at he
    exact ⟨o.out.val,_,o.out.property.choose,o.out.property.choose_spec.1,
      o.out.property.choose_spec.2,fun v => TernaryCubic.hasPoint_arch v _,he⟩
  · rintro ⟨f,t,hd,hp,hs,_,he⟩
    let x : CubicSolubleFiber p := ⟨f,hd,hp,hs⟩
    refine ⟨Quotient.mk _ x,Subtype.ext ?_⟩
    change cubicSolubleEmbedding v₀ hInv p (Quotient.mk _ x) = _
    rw [cubicSolubleEmbedding_mk]
    exact ((orbitClass_eq_iff _ _ t).mpr ⟨1,one_smul _ _⟩).trans he

end SelmerRank.CubicPoint
