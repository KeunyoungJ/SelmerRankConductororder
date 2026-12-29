import SelmerRank.QuarticArchDiscreteGroup
import SelmerRank.QuarticAdelicPlaceWeight

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MulAction
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticBetaArchStabilizerEquiv (q : QuarticAdelicClass K) (f : BinaryQuartic K) :
    stabilizer (quarticBetaGroup q) f ≃
      stabilizer (quarticBetaArchGroup q) (quarticArchEmbedding f) := by
  let F : stabilizer (quarticBetaGroup q) f→stabilizer (quarticBetaArchGroup q) (quarticArchEmbedding f) :=
    fun g=>⟨⟨quarticRationalArchMap g.val.val,⟨g.val.val,g.val.property,rfl⟩⟩,by
      change quarticRationalArchMap g.val.val • quarticArchEmbedding f=quarticArchEmbedding f
      rw [←quarticRationalArchMap_smul]
      exact congrArg quarticArchEmbedding g.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro g h he
    apply Subtype.ext
    apply Subtype.ext
    exact quarticRationalArchMap_injective (congrArg (fun x=>x.val.val) he)
  · intro g
    obtain ⟨u,hu,he⟩ := g.val.property
    let t : quarticBetaGroup q := ⟨u,hu⟩
    have ht : t • f=f := by
      apply quarticArchEmbedding_injective
      change quarticArchEmbedding (u • f)=_
      rw [quarticRationalArchMap_smul,he]
      exact g.property
    refine ⟨⟨t,ht⟩,?_⟩
    apply Subtype.ext
    exact Subtype.ext he

def quarticBetaArchOrbitEquiv (q : QuarticAdelicClass K) (f : BinaryQuartic K) :
    MulAction.orbit (quarticBetaGroup q) f ≃ MulAction.orbit (quarticBetaArchGroup q) (quarticArchEmbedding f) := by
  let F : MulAction.orbit (quarticBetaGroup q) f→MulAction.orbit (quarticBetaArchGroup q) (quarticArchEmbedding f) :=
    fun x=>⟨quarticArchEmbedding x.val,(quarticBetaArch_orbit_iff q f x.val).mpr x.property⟩
  apply Equiv.ofBijective F
  refine ⟨fun _ _ h=>Subtype.ext (quarticArchEmbedding_injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨x,γ,hγ⟩
  obtain ⟨u,hu,he⟩ := γ.property
  refine ⟨⟨u • f,⟨⟨u,hu⟩,rfl⟩⟩,Subtype.ext ?_⟩
  change quarticArchEmbedding (u • f)=x
  rw [quarticRationalArchMap_smul,he]
  exact hγ

theorem quarticBetaArchOrbitEquiv_apply (q : QuarticAdelicClass K) (f : BinaryQuartic K)
    (x : MulAction.orbit (quarticBetaGroup q) f) :
    (quarticBetaArchOrbitEquiv q f x).val=quarticArchEmbedding x.val := rfl

/-- The actual beta subgroup preserves the normalized integral lattice
and each of the rational orbits in it. -/
theorem quarticBetaGroup_integral (q : QuarticAdelicClass K) (f : BinaryQuartic K)
    (hf : quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f))
    (g : quarticBetaGroup q) :
    quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel (g • f)) := by
  let β := quarticAdelicNormalizedBeta q
  let u := β*quarticAdelicDiagonal g.val*β⁻¹
  have hu : u∈quarticAdelicU := g.property
  change quarticAdelicIntegral (β • quarticAdelicModel (g.val • f))
  rw [quarticAdelicModel_smul,←mul_smul,show β*quarticAdelicDiagonal g.val=u*β by dsimp [u]; group,mul_smul]
  exact (quarticAdelicIntegral_smul_iff u hu _).mpr hf

def quarticIntegralOrbitPointEquiv (q : QuarticAdelicClass K) (f : BinaryQuartic K) :
    (Σ o : IntegralOrbitQuotient (quarticBetaGroup q) f
        (fun h=>quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel h)),
      MulAction.orbit (quarticBetaGroup q) o.out.val) ≃
      IntegralOrbitPoint (G:=(PGL(Fin 2,K))ᵐᵒᵖ) f
        (fun h=>quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel h)) := by
  let Γ := quarticBetaGroup q
  let P : BinaryQuartic K→Prop := fun h=>quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel h)
  let Q := IntegralOrbitQuotient Γ f P
  have hP (o : Q) (x : MulAction.orbit Γ o.out.val) : P x.val := by
    obtain ⟨g,hg⟩ := x.property
    rw [←hg]
    exact quarticBetaGroup_integral q o.out.val o.out.property.2 g
  have hO (o : Q) (x : MulAction.orbit Γ o.out.val) : x.val∈MulAction.orbit ((PGL(Fin 2,K))ᵐᵒᵖ) f := by
    obtain ⟨g,hg⟩ := x.property
    obtain ⟨r,hr⟩ := o.out.property.1
    refine ⟨g.val*r,?_⟩
    change (g.val*r) • f=x.val
    change r • f=o.out.val at hr
    rw [mul_smul,hr]
    exact hg
  let F (x : Σ o : Q, MulAction.orbit Γ o.out.val) : IntegralOrbitPoint (G:=(PGL(Fin 2,K))ᵐᵒᵖ) f P :=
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
    have hx : x=x' := Subtype.ext (congrArg (fun y : IntegralOrbitPoint (G:=(PGL(Fin 2,K))ᵐᵒᵖ) f P=>y.val) he)
    cases hx
    rfl
  · intro x
    let o : Q := Quotient.mk _ x
    have he : x.val∈MulAction.orbit Γ o.out.val := Quotient.exact (Quotient.out_eq o).symm
    exact ⟨⟨o,⟨x.val,he⟩⟩,Subtype.ext rfl⟩

end SelmerRank
