import SelmerRank.CubicNormalizedAdelicMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MulAction
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

open CubicSiegel

theorem cubicRationalArchMap_injective : Function.Injective (cubicRationalArchMap (K:=K)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply unop_injective
  apply cubicAdjoint_eq_one_of_units
  intro i j
  apply Matrix.ext
  intro r s
  apply mixedEmbedding_injective K
  rw [←cubicArchAdjointMixedEntry_rational,hg,←cubicRationalArchMap.map_one,
    cubicArchAdjointMixedEntry_rational,unop_one,cubicAdjoint_one]

theorem cubicArchEmbed_injective : Function.Injective (archEmbed (K:=K)) := by
  intro f h he
  let v : InfinitePlace K := Classical.choice inferInstance
  have h' := congrArg TernaryCubic.coordinates (congrFun he v)
  rw [archEmbed,archEmbed,TernaryCubic.coordinates_ofCoordinates,TernaryCubic.coordinates_ofCoordinates] at h'
  have hc : f.coordinates = h.coordinates := funext fun i =>
    (algebraMap K v.Completion).injective (congrFun h' i)
  rw [←TernaryCubic.ofCoordinates_coordinates f,←TernaryCubic.ofCoordinates_coordinates h,hc]

omit [NumberField K] in
theorem cubicRationalArchMap_smul (g : (PGL(Fin 3,K))ᵐᵒᵖ) (f : TernaryCubic K) :
    archEmbed (g • f) = cubicRationalArchMap g • archEmbed f := by
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.unop
  rw [←show op (ProjGenLinGroup.mk G) = g from unop_injective hG,
    cubicProjective_smul_mk,cubicRationalArchMap_mk,archEmbed_transform]
  exact funext fun v => by rw [archAct]; rfl

def cubicBetaArchStabilizerEquiv (q : CubicAdelicClass K) (f : TernaryCubic K) :
    stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f ≃
      stabilizer (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) (archEmbed f) := by
  let F : stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f→stabilizer (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) (archEmbed f) :=
    fun g=>⟨⟨cubicRationalArchMap g.val.val,⟨g.val.val,g.val.property,rfl⟩⟩,by
      change cubicRationalArchMap g.val.val • archEmbed f=archEmbed f
      rw [←cubicRationalArchMap_smul]
      exact congrArg archEmbed g.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro g h he
    apply Subtype.ext
    apply Subtype.ext
    exact cubicRationalArchMap_injective (congrArg (fun x=>x.val.val) he)
  · intro g
    obtain ⟨u,hu,he⟩ := g.val.property
    let t : cubicBetaGroup (cubicAdelicNormalizedBeta q) := ⟨u,hu⟩
    have ht : t • f=f := by
      apply cubicArchEmbed_injective
      change archEmbed (u • f)=_
      rw [cubicRationalArchMap_smul,he]
      exact g.property
    refine ⟨⟨t,ht⟩,?_⟩
    apply Subtype.ext
    exact Subtype.ext he

def cubicBetaArchOrbitEquiv (q : CubicAdelicClass K) (f : TernaryCubic K) :
    MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f ≃ MulAction.orbit (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) (archEmbed f) := by
  let F : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f→MulAction.orbit (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) (archEmbed f) :=
    fun x => ⟨archEmbed x.val,by
      obtain ⟨g,hg⟩ := x.property
      refine ⟨⟨cubicRationalArchMap g.val,⟨g.val,g.property,rfl⟩⟩,?_⟩
      change cubicRationalArchMap g.val • archEmbed f = _
      rw [←cubicRationalArchMap_smul]
      exact congrArg archEmbed hg⟩
  apply Equiv.ofBijective F
  refine ⟨fun _ _ h=>Subtype.ext (cubicArchEmbed_injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨x,γ,hγ⟩
  obtain ⟨u,hu,he⟩ := γ.property
  refine ⟨⟨u • f,⟨⟨u,hu⟩,rfl⟩⟩,Subtype.ext ?_⟩
  change archEmbed (u • f)=x
  rw [cubicRationalArchMap_smul,he]
  exact hγ

theorem cubicBetaArchOrbitEquiv_apply (q : CubicAdelicClass K) (f : TernaryCubic K)
    (x : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f) :
    (cubicBetaArchOrbitEquiv q f x).val=archEmbed x.val := rfl

/-- The actual beta subgroup preserves the normalized integral lattice
and each of the rational orbits in it. -/
theorem cubicBetaGroup_integral (q : CubicAdelicClass K) (f : TernaryCubic K)
    (hf : cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f))
    (g : cubicBetaGroup (cubicAdelicNormalizedBeta q)) :
    cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel (g • f)) := by
  let β := cubicAdelicNormalizedBeta q
  let u := β*cubicAdelicDiagonal g.val*β⁻¹
  have hu : u∈cubicAdelicU := g.property
  change cubicAdelicIntegral (β • cubicAdelicModel (g.val • f))
  rw [cubicAdelicModel_smul,←mul_smul,show β*cubicAdelicDiagonal g.val=u*β by dsimp [u]; group,mul_smul]
  exact (cubicAdelicIntegral_smul_iff u hu _).mpr hf

def cubicIntegralOrbitPointEquiv (q : CubicAdelicClass K) (f : TernaryCubic K) :
    (Σ o : IntegralOrbitQuotient (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f
        (fun h=>cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel h)),
      MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val) ≃
      IntegralOrbitPoint (G:=(PGL(Fin 3,K))ᵐᵒᵖ) f
        (fun h=>cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel h)) := by
  let Γ := cubicBetaGroup (cubicAdelicNormalizedBeta q)
  let P : TernaryCubic K→Prop := fun h=>cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel h)
  let Q := IntegralOrbitQuotient Γ f P
  have hP (o : Q) (x : MulAction.orbit Γ o.out.val) : P x.val := by
    obtain ⟨g,hg⟩ := x.property
    rw [←hg]
    exact cubicBetaGroup_integral q o.out.val o.out.property.2 g
  have hO (o : Q) (x : MulAction.orbit Γ o.out.val) : x.val∈MulAction.orbit ((PGL(Fin 3,K))ᵐᵒᵖ) f := by
    obtain ⟨g,hg⟩ := x.property
    obtain ⟨r,hr⟩ := o.out.property.1
    refine ⟨g.val*r,?_⟩
    change (g.val*r) • f=x.val
    change r • f=o.out.val at hr
    rw [mul_smul,hr]
    exact hg
  let F (x : Σ o : Q, MulAction.orbit Γ o.out.val) : IntegralOrbitPoint (G:=(PGL(Fin 3,K))ᵐᵒᵖ) f P :=
    ⟨x.2.val,hO x.1 x.2,hP x.1 x.2⟩
  have hF (o : Q) (x : MulAction.orbit Γ o.out.val) :
      Quotient.mk (integralOrbitSetoid Γ f P) (F ⟨o,x⟩)=o := by
    calc
      _ = Quotient.mk (integralOrbitSetoid Γ f P) o.out := Quotient.sound x.property
      _ = o := Quotient.out_eq o
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨o,x⟩ ⟨o',x'⟩ he
    have hh := congrArg (Quotient.mk (integralOrbitSetoid Γ f P)) he
    change Quotient.mk _ (F ⟨o,x⟩)=Quotient.mk _ (F ⟨o',x'⟩) at hh
    rw [hF,hF] at hh
    subst o'
    have hx : x=x' := Subtype.ext (congrArg (fun y : IntegralOrbitPoint (G:=(PGL(Fin 3,K))ᵐᵒᵖ) f P=>y.val) he)
    cases hx
    rfl
  · intro x
    let o : Q := Quotient.mk _ x
    have he : x.val∈MulAction.orbit Γ o.out.val := Quotient.exact (Quotient.out_eq o).symm
    exact ⟨⟨o,⟨x.val,he⟩⟩,Subtype.ext rfl⟩

end SelmerRank
