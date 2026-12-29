import SelmerRank.RepresentationCentralFixedLift

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank

variable {F : Type} [Field F] [CharZero F]
local notation "L" => AlgebraicClosure F
local notation "j" => algebraMap F L

/-- Entrywise fixed matrices descend through the actual algebraMap,
and the descended determinant stays nonzero. -/
theorem generalLinear_fixed_descends {n : Type} [Fintype n] [DecidableEq n]
    (g : GL n L) (hfix : ∀ σ : GaloisAut F, GeneralLinearGroup.map σ.toRingHom g=g) :
    ∃ g₀ : GL n F, GeneralLinearGroup.map j g₀=g := by
  have hr (i j' : n) : ∃ x : F, algebraMap F L x=g i j' := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (g i j')).mpr
    intro σ
    exact (GeneralLinearGroup.map_apply σ.toRingHom i j' g).symm.trans
      (congrArg (fun h : GL n L=>h i j') (hfix σ))
  let A : Matrix n n F := fun i j' => (hr i j').choose
  have hA : A.map (algebraMap F L)=(g:Matrix n n L) := by
    ext i j'
    exact (hr i j').choose_spec
  have hdet : A.det≠0 := by
    intro he
    have h := congrArg Matrix.det hA
    change (RingHom.mapMatrix (algebraMap F L) A).det=(g:Matrix n n L).det at h
    rw [← RingHom.map_det,he,map_zero] at h
    exact (Units.ne_zero (GeneralLinearGroup.det g)) h.symm
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hdet,?_⟩
  apply Units.ext
  exact hA

/-- The determinant-kernel condition is preserved by descent because
the base-field embedding is injective. -/
theorem matrixDetKernel_fixed_descends (a b k : ℕ)
    (g : (matrixDetPair (F:=L) a b k).ker)
    (hfix : ∀ σ : GaloisAut F, matrixDetKernelMap a b k σ.toRingHom g=g) :
    ∃ g₀ : (matrixDetPair (F:=F) a b k).ker, matrixDetKernelMap a b k j g₀=g := by
  obtain ⟨A,hA⟩ := generalLinear_fixed_descends g.val.1 (fun σ =>
    congrArg (fun h : (matrixDetPair (F:=L) a b k).ker=>h.val.1) (hfix σ))
  obtain ⟨B,hB⟩ := generalLinear_fixed_descends g.val.2 (fun σ =>
    congrArg (fun h : (matrixDetPair (F:=L) a b k).ker=>h.val.2) (hfix σ))
  have hm : matrixPairMap a b j (A,B)=g.val := Prod.ext hA hB
  have hmem : (A,B)∈(matrixDetPair (F:=F) a b k).ker := by
    change matrixDetPair a b k (A,B)=1
    have he : Units.map (algebraMap F L).toMonoidHom (matrixDetPair a b k (A,B))=1 := by
      calc
        _ = matrixDetPair a b k (matrixPairMap a b (algebraMap F L) (A,B)) :=
          (matrixDetPair_map a b k (algebraMap F L) (A,B)).symm
        _ = 1 := by rw [hm]; exact g.property
    apply Units.ext
    apply (algebraMap F L).injective
    exact congrArg (fun u : Lˣ => (u:L)) he
  exact ⟨⟨(A,B),hmem⟩,Subtype.ext hm⟩

variable (a b k : ℕ) (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0)

omit [CharZero F] in
theorem matrixDetKernelMap_base_fixed (g : (matrixDetPair (F:=F) a b k).ker) (σ : GaloisAut F) :
    matrixDetKernelMap a b k σ.toRingHom (matrixDetKernelMap a b k j g)=matrixDetKernelMap a b k j g := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    ext i j'
    change σ (algebraMap F L (g.val.1 i j'))=algebraMap F L (g.val.1 i j')
    exact σ.commutes _
  · apply Units.ext
    ext i j'
    change σ (algebraMap F L (g.val.2 i j'))=algebraMap F L (g.val.2 i j')
    exact σ.commutes _

/-- A fixed point in the geometric central quotient of the
determinant-constrained matrix group descends to a rational matrix
orbit. The proof uses the weight-one representative normalization. -/
theorem matrixCentralQuotient_fixed_iff_range (ha : 0<a) (hb : 0<b) (h : r=1∨s=1)
    (q : matrixCentralQuotient (F:=L) a b k r s hdet) :
    matrixCentralFixed a b k r s hdet q ↔
      q∈(matrixCentralQuotientMap a b k r s hdet j).range := by
  constructor
  · intro hq
    obtain ⟨g,hg,hfix⟩ := matrixCentralFixed_has_fixedRepresentative a b k r s hdet ha hb h q hq
    obtain ⟨g₀,hg₀⟩ := matrixDetKernel_fixed_descends a b k g hfix
    exact ⟨QuotientGroup.mk' _ g₀,by rw [matrixCentralQuotientMap_mk,hg₀,hg]⟩
  · rintro ⟨q₀,rfl⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ q₀
    intro σ
    rw [matrixCentralQuotientMap_mk,matrixCentralQuotientMap_mk,matrixDetKernelMap_base_fixed]

/-- The rational central quotient injects into the geometric quotient.
A scalar relating two rational representatives is itself rational,
by uniqueness of the central torus parameter. -/
theorem matrixCentralQuotient_base_injective (ha : 0<a) (hb : 0<b) (h : r=1∨s=1) :
    Function.Injective (matrixCentralQuotientMap a b k r s hdet j) := by
  intro q q' hqq
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ q
  obtain ⟨g',rfl⟩ := QuotientGroup.mk'_surjective _ q'
  rw [matrixCentralQuotientMap_mk,matrixCentralQuotientMap_mk] at hqq
  obtain ⟨t,ht⟩ := (QuotientGroup.eq_iff_div_mem.mp hqq :
    matrixDetKernelMap a b k j g / matrixDetKernelMap a b k j g' ∈
      (matrixCentralTorus (F:=L) a b k r s hdet).range)
  have hfix (σ : GaloisAut F) : σ (t:L)=t := by
    have he := congrArg (matrixDetKernelMap a b k σ.toRingHom) ht
    rw [matrixCentralTorus_map,map_div,matrixDetKernelMap_base_fixed,matrixDetKernelMap_base_fixed,← ht] at he
    have hh := matrixCentralTorus_injective a b k ha hb r s hdet h he
    exact congrArg Units.val hh
  obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (t:L)).mpr hfix
  have hu₀ : u≠0 := by intro he; rw [he,map_zero] at hu; exact t.ne_zero hu.symm
  let u₀ := Units.mk0 u hu₀
  have he : Units.map (algebraMap F L) u₀=t := Units.ext hu
  have hrel : matrixCentralTorus a b k r s hdet u₀=g/g' := by
    apply matrixDetKernelMap_injective a b k j
    rw [matrixCentralTorus_map,he,map_div,ht]
  exact QuotientGroup.eq_iff_div_mem.mpr ⟨u₀,hrel⟩

/-- The actual rational matrix quotient, identified with Galois-fixed
geometric points of that quotient. -/
def matrixCentralFixedEquiv (ha : 0<a) (hb : 0<b) (h : r=1∨s=1) :
    matrixCentralQuotient (F:=F) a b k r s hdet ≃
      {q : matrixCentralQuotient (F:=L) a b k r s hdet // matrixCentralFixed a b k r s hdet q} :=
  Equiv.ofBijective
    (fun q => ⟨matrixCentralQuotientMap a b k r s hdet j q,
      (matrixCentralQuotient_fixed_iff_range a b k r s hdet ha hb h _).mpr ⟨q,rfl⟩⟩)
    ⟨fun _ _ he => matrixCentralQuotient_base_injective a b k r s hdet ha hb h (congrArg Subtype.val he),
      fun q => by
        obtain ⟨q₀,hq₀⟩ := (matrixCentralQuotient_fixed_iff_range a b k r s hdet ha hb h q.val).mp q.property
        exact ⟨q₀,Subtype.ext hq₀⟩⟩

end SelmerRank
