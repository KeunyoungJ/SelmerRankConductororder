import SelmerRank.QuarticLocalProjective
import SelmerRank.QuarticLocalComparison
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Restricted product of the actual local projective groups, with
respect to their integral subgroups. -/
abbrev QuarticFiniteAdeles (K : Type) [Field K] [NumberField K] :=
  RestrictedProduct (fun v : FinitePrime K=>LocalQuarticPGL v)
    (fun v=>↑(localQuarticU v)) Filter.cofinite

def quarticAdelicU : Subgroup (QuarticFiniteAdeles K) where
  carrier := {g | ∀ v,g v∈localQuarticU v}
  one_mem' := fun v=>(localQuarticU v).one_mem
  mul_mem' := fun hg hh v=>(localQuarticU v).mul_mem (hg v) (hh v)
  inv_mem' := fun hg v=>(localQuarticU v).inv_mem (hg v)

def rationalQuarticLocalMap (v : FinitePrime K) : (PGL(Fin 2,K))ᵐᵒᵖ→*LocalQuarticPGL v where
  toFun g := op (ProjGenLinGroup.map (algebraMap K (LocalField v)) g.unop)
  map_one' := by simp
  map_mul' g h := by simp [unop_mul,op_mul,map_mul]

theorem rationalQuarticLocalMap_mk (v : FinitePrime K) (g : GL (Fin 2) K) :
    rationalQuarticLocalMap v (op (ProjGenLinGroup.mk g)) =
      op (ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap K (LocalField v)) g)) := by
  change op (ProjGenLinGroup.map (algebraMap K (LocalField v)) (ProjGenLinGroup.mk g))=_
  rw [ProjGenLinGroup.map_mk]

theorem rationalGL2_eventually_integral (g : GL (Fin 2) K) :
    ∀ᶠ v : FinitePrime K in cofinite,
      localGL2 v (GeneralLinearGroup.map (algebraMap K (LocalField v)) g).val := by
  have hentries : ∀ᶠ v : FinitePrime K in cofinite,∀ i j,coeffOrder v (g.val i j)=0 :=
    Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (fun j=>coeffOrder_cofinite (g.val i j)))
  filter_upwards [hentries,coeffOrder_cofinite g.val.det] with v hv hd
  refine ⟨?_,?_⟩
  · intro i j
    change localValuation v (algebraMap K (LocalField v) (g.val i j))≤1
    exact localValuation_algebraMap_le_one v _ (by rw [hv])
  · change localValuation v (g.val.map (algebraMap K (LocalField v))).det=1
    have he : (g.val.map (algebraMap K (LocalField v))).det = algebraMap K (LocalField v) g.val.det :=
      ((algebraMap K (LocalField v)).map_det g.val).symm
    rw [he,localValuation_algebraMap_exp v g.det_ne_zero,hd,neg_zero,WithZero.exp_zero]

theorem rationalQuarticLocalMap_eventually (g : (PGL(Fin 2,K))ᵐᵒᵖ) :
    ∀ᶠ v : FinitePrime K in cofinite,rationalQuarticLocalMap v g∈localQuarticU v := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have hg : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  rw [←hg]
  filter_upwards [rationalGL2_eventually_integral a] with v hv
  rw [rationalQuarticLocalMap_mk,localQuarticU_mem_mk,localProjectiveRightRel_one_iff]
  exact ⟨1,one_ne_zero,_,hv,by rw [one_smul]⟩

/-- Diagonal rational projectivities give actual finite adeles. -/
def quarticAdelicDiagonal : (PGL(Fin 2,K))ᵐᵒᵖ →* QuarticFiniteAdeles K where
  toFun g := RestrictedProduct.mk (fun v=>rationalQuarticLocalMap v g) (rationalQuarticLocalMap_eventually g)
  map_one' := by ext v; exact map_one (rationalQuarticLocalMap v)
  map_mul' g h := by ext v; exact map_mul (rationalQuarticLocalMap v) g h

theorem quarticAdelicDiagonal_apply (g : (PGL(Fin 2,K))ᵐᵒᵖ) (v : FinitePrime K) :
    quarticAdelicDiagonal g v=rationalQuarticLocalMap v g := rfl

local instance quarticAdelicCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

abbrev QuarticLocalModels (K : Type) [Field K] [NumberField K] :=
  ∀ v : FinitePrime K,BinaryQuartic (LocalField v)

instance quarticAdelicMulAction : MulAction (QuarticFiniteAdeles K) (QuarticLocalModels K) where
  smul g f := fun v=>g v • f v
  one_smul f := funext fun v=>one_smul (LocalQuarticPGL v) (f v)
  mul_smul g h f := funext fun v=>mul_smul (g v) (h v) (f v)

def quarticAdelicModel (f : BinaryQuartic K) : QuarticLocalModels K :=
  fun v=>f.map (algebraMap K (LocalField v))

def quarticAdelicIntegral (f : QuarticLocalModels K) : Prop :=
  ∀ v,(f v).IsLocalIntegral v

theorem quarticAdelicIntegral_smul_iff (u : QuarticFiniteAdeles K) (hu : u∈quarticAdelicU)
    (f : QuarticLocalModels K) : quarticAdelicIntegral (u • f) ↔ quarticAdelicIntegral f := by
  constructor
  · intro h v
    exact (localQuarticU_integral_iff v (u v) (hu v) (f v)).mp (h v)
  · intro h v
    exact (localQuarticU_integral_iff v (u v) (hu v) (f v)).mpr (h v)

theorem quarticAdelicModel_smul (g : (PGL(Fin 2,K))ᵐᵒᵖ) (f : BinaryQuartic K) :
    quarticAdelicModel (g • f)=quarticAdelicDiagonal g • quarticAdelicModel f := by
  funext v
  change (g • f).map (algebraMap K (LocalField v))=rationalQuarticLocalMap v g •
    f.map (algebraMap K (LocalField v))
  exact QuarticPoint.transform_map (algebraMap K (LocalField v)) f g.unop

end SelmerRank
