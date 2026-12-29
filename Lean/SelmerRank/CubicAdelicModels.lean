import SelmerRank.CubicLocalAdmissible
import SelmerRank.AdelicAdmissibleProduct

set_option autoImplicit false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev CubicLocalModels (K : Type) [Field K] [NumberField K] :=
  ∀ v : FinitePrime K, TernaryCubic (LocalField v)

instance cubicAdelicMulAction : MulAction (CubicFiniteAdeles K) (CubicLocalModels K) where
  smul g f v := g v • f v
  one_smul f := funext fun v => one_smul (LocalCubicPGL v) (f v)
  mul_smul g h f := funext fun v => mul_smul (g v) (h v) (f v)

def cubicAdelicModel (f : TernaryCubic K) : CubicLocalModels K :=
  fun v => TernaryCubic.ofCoordinates (fun i => algebraMap K (LocalField v) (f.coordinates i))

def cubicAdelicIntegral (f : CubicLocalModels K) : Prop :=
  ∀ v, (f v).IsLocalIntegral v

theorem cubicAdelicIntegral_smul_iff (u : CubicFiniteAdeles K) (hu : u ∈ cubicAdelicU)
    (f : CubicLocalModels K) : cubicAdelicIntegral (u • f) ↔ cubicAdelicIntegral f :=
  ⟨fun h v => (localCubicU_integral_iff v (u v) (hu v) (f v)).mp (h v),
    fun h v => (localCubicU_integral_iff v (u v) (hu v) (f v)).mpr (h v)⟩

theorem cubicAdelicModel_smul (g : (PGL(Fin 3,K))ᵐᵒᵖ) (f : TernaryCubic K) :
    cubicAdelicModel (g • f) = cubicAdelicDiagonal g • cubicAdelicModel f := by
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.unop
  rw [← show op (ProjGenLinGroup.mk G) = g from unop_injective hG]
  funext v
  change cubicAdelicModel (op (ProjGenLinGroup.mk G) • f) v =
    rationalCubicLocalMap v (op (ProjGenLinGroup.mk G)) • cubicAdelicModel f v
  rw [rationalCubicLocalMap_mk,cubicProjective_smul_mk,cubicProjective_smul_mk]
  exact CubicSiegel.map_transform (algebraMap K (LocalField v)) G.val f

theorem cubicAdelicModel_disc (f : TernaryCubic K) (v : FinitePrime K) :
    (cubicAdelicModel f v).discriminant v =
      algebraMap K (LocalField v) (ternaryCubicDiscriminant f.coordinates) := by
  unfold cubicAdelicModel TernaryCubic.discriminant
  rw [TernaryCubic.coordinates_ofCoordinates,ternaryCubicDiscriminant_map]

theorem cubicAdelicModel_eventually_good (f : TernaryCubic K)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    ∀ᶠ v : FinitePrime K in cofinite, ∃ hf : (cubicAdelicModel f v).IsLocalIntegral v,
      localNatOrder v (ternaryCubicDiscriminant ((cubicAdelicModel f v).localIntegralCoeffs v hf)) = 0 := by
  have hcoeff : ∀ᶠ v : FinitePrime K in cofinite,
      ∀ i, coeffOrder v (f.coordinates i) = 0 :=
    eventually_all.mpr (fun i => coeffOrder_cofinite (f.coordinates i))
  filter_upwards [hcoeff,coeffOrder_cofinite (ternaryCubicDiscriminant f.coordinates)] with v hc hΔ
  have hi : (cubicAdelicModel f v).IsLocalIntegral v := by
    intro i
    rw [cubicAdelicModel,TernaryCubic.coordinates_ofCoordinates]
    exact localValuation_algebraMap_le_one v _ (by rw [hc])
  refine ⟨hi,?_⟩
  have hn : (cubicAdelicModel f v).discriminant v ≠ 0 := by
    rw [cubicAdelicModel_disc]
    exact (map_ne_zero _).mpr hd
  have hraw : ternaryCubicDiscriminant ((cubicAdelicModel f v).localIntegralCoeffs v hi) ≠ 0 := by
    intro h
    exact hn (by rw [← (cubicAdelicModel f v).localIntegralDiscriminant_map v hi,h,ZeroMemClass.coe_zero])
  apply residueThreshold_injective
  rw [← localNatOrder_val v _ hraw,(cubicAdelicModel f v).localIntegralDiscriminant_map v hi,
    cubicAdelicModel_disc,localValuation_algebraMap_exp v hd,hΔ,neg_zero]
  rfl

end SelmerRank
