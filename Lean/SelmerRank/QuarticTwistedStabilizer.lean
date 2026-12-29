import SelmerRank.QuarticLocalComparison
import SelmerRank.OrbitAveraging

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticDescent
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]
local notation "Kbar" => AlgebraicClosure K
local notation "j" => algebraMap K Kbar
local notation "G" => PGL(Fin 2,Kbar)

def RationalStab (f : BinaryQuartic K) := MulAction.stabilizer (PGL(Fin 2,K))ᵐᵒᵖ f

def FixedStab (f : BinaryQuartic K) :=
  {g : G // op g • f.map j=f.map j ∧ projectiveLinearFixed g}

def rationalStabEquivFixed (f : BinaryQuartic K) : RationalStab f ≃ FixedStab f := by
  let m (s : RationalStab f) : FixedStab f :=
    ⟨ProjGenLinGroup.map j s.val.unop,by
      rw [←transform_map]
      exact congrArg (fun t : BinaryQuartic K => t.map j) s.property,
      (projectiveLinear_fixed_iff_range _).mpr ⟨s.val.unop,rfl⟩⟩
  refine Equiv.ofBijective m ⟨fun s t he => ?_,?_⟩
  · apply Subtype.ext
    apply unop_injective
    exact projectiveLinear_base_injective (congrArg Subtype.val he)
  · intro h
    obtain ⟨g,hg⟩ := (projectiveLinear_fixed_iff_range h.val).mp h.property.2
    have ht : op g • f=f := by
      apply BinaryQuartic.map_injective j
      change (op g • f).map j=f.map j
      rw [transform_map,hg]
      exact h.property.1
    exact ⟨⟨op g,ht⟩,Subtype.ext hg⟩

variable (p : Pair K)
local notation "C" => geometricCanonicalQuartic p
local notation "S" => MulAction.stabilizer (PGL(Fin 2,Kbar))ᵐᵒᵖ C

theorem canonical_commute (s t : G) (hs : op s • C=C) (ht : op t • C=C) :
    s*t=t*s := by
  let a : S := ⟨op s,hs⟩
  let b : S := ⟨op t,ht⟩
  have he : a*b=b*a := by
    apply (geometricQuarticStabilizerTorsionEquiv p).injective
    apply Subtype.ext
    rw [geometricQuarticStabilizerTorsion_mul,geometricQuarticStabilizerTorsion_mul,add_comm]
  exact (congrArg (fun z : S => z.val.unop) he).symm

theorem transportStab (f : Fiber p) (s : G) :
    op s • f.val.map j=f.val.map j ↔
      op ((transport p f)⁻¹*s*transport p f) • C=C := by
  let T := transport p f
  have hT : op T • f.val.map j=C := transport_spec p f
  rw [←hT,op_mul,op_mul,mul_smul,mul_smul,←mul_smul (op T⁻¹),
    ←op_mul,mul_inv_cancel,op_one,one_smul]
  exact ⟨fun h=>by rw [h],fun h=> (MulAction.injective (op T)) h⟩

theorem transportStab_fixed (f : Fiber p) (s : G) (hs : op s • f.val.map j=f.val.map j) :
    projectiveLinearFixed s ↔ projectiveLinearFixed ((transport p f)⁻¹*s*transport p f) := by
  let T := transport p f
  let a := T⁻¹*s*T
  have ha : op a • C=C := (transportStab p f s).mp hs
  apply forall_congr'
  intro σ
  let γ := conjugate σ
  let d := T⁻¹*γ T
  have hd : op d • C=C := (diff p f σ).property
  have hcomm : d*a=a*d := canonical_commute p d a hd ha
  have hT : γ T=T*d := by dsimp [d]; group
  change γ s=s ↔ γ a=a
  constructor
  · intro h
    change γ (T⁻¹*s*T)=a
    rw [map_mul,map_mul,map_inv,h,hT,_root_.mul_inv_rev]
    change d⁻¹*T⁻¹*s*(T*d)=a
    rw [show d⁻¹*T⁻¹*s*(T*d)=d⁻¹*(a*d) by dsimp [a]; group,←hcomm,←mul_assoc,inv_mul_cancel,one_mul]
  · intro h
    have he : s=T*a*T⁻¹ := by dsimp [a]; group
    calc
      γ s=γ (T*a*T⁻¹) := congrArg γ he
      _=T*d*a*(T*d)⁻¹ := by rw [map_mul,map_mul,map_inv,h,hT]
      _=T*a*T⁻¹ := by
        rw [_root_.mul_inv_rev,show T*d*a=T*(d*a) by group,hcomm]
        group
      _=s := he.symm

def fixedStabTransport (f : Fiber p) :
    FixedStab f.val ≃ FixedStab (trivialQuartic p.val.1 p.val.2) := by
  let T := transport p f
  have hc : (trivialQuartic p.val.1 p.val.2).map j=C := trivialQuartic_map _ _ _
  let m (s : FixedStab f.val) : FixedStab (trivialQuartic p.val.1 p.val.2) :=
    ⟨T⁻¹*s.val*T,by
      rw [hc]
      exact (transportStab p f s.val).mp s.property.1,
      (transportStab_fixed p f s.val s.property.1).mp s.property.2⟩
  refine Equiv.ofBijective m ⟨fun s t h=> ?_,?_⟩
  · apply Subtype.ext
    have he : T⁻¹*s.val*T=T⁻¹*t.val*T := congrArg Subtype.val h
    exact mul_left_cancel (mul_right_cancel he)
  · intro t
    let s := T*t.val*T⁻¹
    have he : T⁻¹*s*T=t.val := by dsimp [s]; group
    have hs : op s • f.val.map j=f.val.map j := by
      apply (transportStab p f s).mpr
      rw [he,←hc]
      exact t.property.1
    have ht : projectiveLinearFixed s :=
      (transportStab_fixed p f s hs).mpr (he.symm ▸ t.property.2)
    exact ⟨⟨s,hs,ht⟩,Subtype.ext he⟩

def rationalStabEquiv (f : Fiber p) :
    RationalStab f.val ≃ {P : (shortCurve p).toAffine.Point // 2 • P=0} :=
  (rationalStabEquivFixed f.val).trans ((fixedStabTransport p f).trans
    ((rationalStabEquivFixed (trivialQuartic p.val.1 p.val.2)).symm.trans
      (trivialQuarticRationalTorsionEquiv p)))

theorem rationalStab_card (f : Fiber p) :
    Nat.card (RationalStab f.val) = Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0} :=
  Nat.card_congr (rationalStabEquiv p f)

end SelmerRank.QuarticDescent
