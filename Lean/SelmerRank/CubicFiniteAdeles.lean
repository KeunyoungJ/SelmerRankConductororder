import SelmerRank.QuarticAdjointIntegralGroup

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField Filter
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

abbrev LocalCubicPGL := (PGL(Fin 3,LocalField v))ᵐᵒᵖ

def localCubicIntegralMap (g : GL (Fin 3) (LocalIntegers v)) : LocalCubicPGL v :=
  op (ProjGenLinGroup.mk (GeneralLinearGroup.map (LocalIntegers v).subtype g))

def localCubicU : Subgroup (LocalCubicPGL v) :=
  ((ProjGenLinGroup.mk.comp (GeneralLinearGroup.map (n:=Fin 3) (LocalIntegers v).subtype)).range).op

theorem localCubicIntegralMap_range :
    Set.range (localCubicIntegralMap v) = (localCubicU v : Set (LocalCubicPGL v)) := by
  ext g
  constructor
  · rintro ⟨G,rfl⟩
    exact ⟨G,rfl⟩
  · rintro ⟨G,hG⟩
    exact ⟨G,unop_injective hG⟩

theorem localCubicU_image :
    (fun A : GL (Fin 3) (LocalField v) => op (ProjGenLinGroup.mk A)) ''
      {A | localGL v A.val} = (localCubicU v : Set (LocalCubicPGL v)) := by
  rw [←localCubicIntegralMap_range]
  ext g
  constructor
  · rintro ⟨A,hA,rfl⟩
    let G : GL (Fin 3) (LocalIntegers v) :=
      GeneralLinearGroup.mk'' (localGL_lift v A.val hA) (localGL_lift_det_unit v A.val hA)
    have h : GeneralLinearGroup.map (LocalIntegers v).subtype G = A := Units.ext rfl
    exact ⟨G,by rw [localCubicIntegralMap,h]⟩
  · rintro ⟨G,rfl⟩
    exact ⟨GeneralLinearGroup.map (LocalIntegers v).subtype G,
      localGL_of_integral v G.val (Units.isUnit G.det),rfl⟩

theorem localCubicU_mem_gl (G : GL (Fin 3) (LocalField v)) (hG : localGL v G.val) :
    op (ProjGenLinGroup.mk G) ∈ localCubicU v :=
  by rw [← SetLike.mem_coe,←localCubicU_image]; exact ⟨G,hG,rfl⟩

theorem localCubicU_isCompact : IsCompact (localCubicU v : Set (LocalCubicPGL v)) := by
  rw [←localCubicIntegralMap_range]
  have hm : Continuous (GeneralLinearGroup.map (n:=Fin 3) (LocalIntegers v).subtype) :=
    Continuous.generalLinearGroup_map continuous_subtype_val
  have hc : Continuous (localCubicIntegralMap v) :=
    (MulOpposite.opHomeomorph.continuous).comp (projectiveGL_mk_continuous.comp hm)
  let : CompactSpace (Matrix (Fin 3) (Fin 3) (LocalIntegers v)) := by
    change CompactSpace (Fin 3→Fin 3→LocalIntegers v)
    infer_instance
  let : CompactSpace (GL (Fin 3) (LocalIntegers v)) := by
    change CompactSpace (Matrix (Fin 3) (Fin 3) (LocalIntegers v))ˣ
    infer_instance
  exact isCompact_range hc


theorem matrixGL3_open_entries_det {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (A B : Set R) (hA : IsOpen A) (hB : IsOpen B) :
    IsOpen {g : GL (Fin 3) R | (∀ i j,g.val i j∈A) ∧ g.val.det∈B} := by
  have hc : Continuous (fun g : GL (Fin 3) R=>g.val) := Units.continuous_val
  have he (i j : Fin 3) : Continuous (fun g : GL (Fin 3) R=>g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  have hentry (i j : Fin 3) : IsOpen {g : GL (Fin 3) R | g.val i j∈A} :=
    hA.preimage (he i j)
  have hh : IsOpen {g : GL (Fin 3) R | ∀ i j,g.val i j∈A} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i=>isOpen_iInter_of_finite (hentry i))
  have hdet : IsOpen {g : GL (Fin 3) R | g.val.det∈B} :=
    hB.preimage (hc.matrix_det)
  exact hh.inter hdet

theorem localGL3_isOpen :
    IsOpen {g : GL (Fin 3) (LocalField v) | localGL v g.val} := by
  let A : Set (LocalField v) := LocalIntegers v
  let B : Set (LocalField v) := {x | localValuation v x=1}
  have hA : IsOpen A := Valued.isOpen_valuationSubring (LocalField v)
  have hB : IsOpen B := valuation_one_isOpen
  exact matrixGL3_open_entries_det A B hA hB

theorem localCubicU_isOpen : IsOpen (localCubicU v : Set (LocalCubicPGL v)) := by
  rw [←localCubicU_image]
  exact (MulOpposite.opHomeomorph.isOpenMap.comp projectiveGL_mk_isOpenMap) _ (localGL3_isOpen v)

end SelmerRank
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Restricted product of the actual local projective groups, with
respect to their integral subgroups. -/
abbrev CubicFiniteAdeles (K : Type) [Field K] [NumberField K] :=
  RestrictedProduct (fun v : FinitePrime K=>LocalCubicPGL v)
    (fun v=>↑(localCubicU v)) Filter.cofinite

def cubicAdelicU : Subgroup (CubicFiniteAdeles K) where
  carrier := {g | ∀ v,g v∈localCubicU v}
  one_mem' := fun v=>(localCubicU v).one_mem
  mul_mem' := fun hg hh v=>(localCubicU v).mul_mem (hg v) (hh v)
  inv_mem' := fun hg v=>(localCubicU v).inv_mem (hg v)

def rationalCubicLocalMap (v : FinitePrime K) : (PGL(Fin 3,K))ᵐᵒᵖ→*LocalCubicPGL v where
  toFun g := op (ProjGenLinGroup.map (algebraMap K (LocalField v)) g.unop)
  map_one' := by simp
  map_mul' g h := by simp [unop_mul,op_mul,map_mul]

theorem rationalCubicLocalMap_mk (v : FinitePrime K) (g : GL (Fin 3) K) :
    rationalCubicLocalMap v (op (ProjGenLinGroup.mk g)) =
      op (ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap K (LocalField v)) g)) := by
  change op (ProjGenLinGroup.map (algebraMap K (LocalField v)) (ProjGenLinGroup.mk g))=_
  rw [ProjGenLinGroup.map_mk]

theorem rationalGL3_eventually_integral (g : GL (Fin 3) K) :
    ∀ᶠ v : FinitePrime K in cofinite,
      localGL v (GeneralLinearGroup.map (algebraMap K (LocalField v)) g).val := by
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

theorem rationalCubicLocalMap_eventually (g : (PGL(Fin 3,K))ᵐᵒᵖ) :
    ∀ᶠ v : FinitePrime K in cofinite,rationalCubicLocalMap v g∈localCubicU v := by
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have hg : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  rw [←hg]
  filter_upwards [rationalGL3_eventually_integral a] with v hv
  rw [rationalCubicLocalMap_mk]
  exact localCubicU_mem_gl _ _ hv

/-- Diagonal rational projectivities give actual finite adeles. -/
def cubicAdelicDiagonal : (PGL(Fin 3,K))ᵐᵒᵖ →* CubicFiniteAdeles K where
  toFun g := RestrictedProduct.mk (fun v=>rationalCubicLocalMap v g) (rationalCubicLocalMap_eventually g)
  map_one' := by ext v; exact map_one (rationalCubicLocalMap v)
  map_mul' g h := by ext v; exact map_mul (rationalCubicLocalMap v) g h

theorem cubicAdelicDiagonal_apply (g : (PGL(Fin 3,K))ᵐᵒᵖ) (v : FinitePrime K) :
    cubicAdelicDiagonal g v=rationalCubicLocalMap v g := rfl

instance cubicLocalU_compactSpace (v : FinitePrime K) : CompactSpace (localCubicU v) :=
  isCompact_iff_compactSpace.mp (localCubicU_isCompact v)

instance cubicLocalU_openFact :
    Fact (∀ v : FinitePrime K,IsOpen (localCubicU v : Set (LocalCubicPGL v))) :=
  ⟨localCubicU_isOpen⟩

theorem cubicAdelicU_isCompact :
    IsCompact (cubicAdelicU (K:=K) : Set (CubicFiniteAdeles K)) := by
  let R := fun v : FinitePrime K=>LocalCubicPGL v
  let A := fun v : FinitePrime K=>(localCubicU v : Set (LocalCubicPGL v))
  let f := RestrictedProduct.structureMap R A Filter.cofinite
  have h : Set.range f=(cubicAdelicU (K:=K) : Set (CubicFiniteAdeles K)) :=
    RestrictedProduct.range_structureMap (𝓕:=Filter.cofinite) R A
  rw [←h]
  let : ∀ i : FinitePrime K, CompactSpace (A i) := fun i=>cubicLocalU_compactSpace i
  exact isCompact_range (RestrictedProduct.isEmbedding_structureMap (R:=R) (A:=A) (𝓕:=Filter.cofinite)).continuous

theorem cubicAdelicU_isOpen :
    IsOpen (cubicAdelicU (K:=K) : Set (CubicFiniteAdeles K)) :=
  RestrictedProduct.isOpen_forall_mem (localCubicU_isOpen (K:=K))

instance cubicFiniteAdeles_topologicalGroup : IsTopologicalGroup (CubicFiniteAdeles K) :=
  RestrictedProduct.isTopologicalGroup (fun v : FinitePrime K=>LocalCubicPGL v)
    (B:=localCubicU)

instance cubicFiniteAdeles_locallyCompact : LocallyCompactSpace (CubicFiniteAdeles K) := by
  exact (cubicAdelicU_isCompact (K:=K)).locallyCompactSpace_of_mem_nhds_of_group
    ((cubicAdelicU_isOpen (K:=K)).mem_nhds (cubicAdelicU (K:=K)).one_mem)

end SelmerRank



