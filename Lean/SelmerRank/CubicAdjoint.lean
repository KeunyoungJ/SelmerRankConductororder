import SelmerRank.CubicFiniteAdeles

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField
open scoped Classical MatrixGroups NumberField Topology
namespace SelmerRank
variable {F : Type} [Field F]
local notation "G" => PGL(Fin 3,F)
local notation "M" => Matrix (Fin 3) (Fin 3) F

def cubicGLAdjoint (g : GL (Fin 3) F) (X : M) : M :=
  g.val * X * (g⁻¹).val

theorem cubicGLAdjoint_scalar (u : Fˣ) (X : M) :
    cubicGLAdjoint (GeneralLinearGroup.scalar (Fin 3) u) X=X := by
  have hs (v : Fˣ) : (GeneralLinearGroup.scalar (Fin 3) v).val=(v:F) • (1:M) := by
    ext i j
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  rw [cubicGLAdjoint,←map_inv,hs,hs,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_smul,Units.inv_mul,one_smul]

theorem cubicGLAdjoint_mul (g h : GL (Fin 3) F) (X : M) :
    cubicGLAdjoint (g*h) X=cubicGLAdjoint g (cubicGLAdjoint h X) := by
  simp only [cubicGLAdjoint,_root_.mul_inv_rev,Units.val_mul]
  noncomm_ring

def cubicAdjoint (g : G) (X : M) : M :=
  cubicGLAdjoint (ProjGenLinGroup.mk_surjective g).choose X

theorem cubicAdjoint_mk (g : GL (Fin 3) F) (X : M) :
    cubicAdjoint (ProjGenLinGroup.mk g) X=cubicGLAdjoint g X := by
  let h := (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk g)).choose
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk g)).choose_spec
  change cubicGLAdjoint h X=cubicGLAdjoint g X
  rw [←hu,cubicGLAdjoint_mul,cubicGLAdjoint_scalar]

theorem cubicAdjoint_mul (g h : G) (X : M) :
    cubicAdjoint (g*h) X=cubicAdjoint g (cubicAdjoint h X) := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨h,rfl⟩ := ProjGenLinGroup.mk_surjective h
  rw [←map_mul,cubicAdjoint_mk,cubicAdjoint_mk,cubicAdjoint_mk,cubicGLAdjoint_mul]

theorem cubicAdjoint_one (X : M) : cubicAdjoint (1:G) X=X := by
  rw [←map_one (ProjGenLinGroup.mk (n:=Fin 3) (R:=F)),cubicAdjoint_mk]
  simp [cubicGLAdjoint]

theorem cubicAdjoint_add (g : G) (X Y : M) :
    cubicAdjoint g (X+Y)=cubicAdjoint g X+cubicAdjoint g Y := by
  simp [cubicAdjoint,cubicGLAdjoint,mul_add,add_mul]

theorem cubicAdjoint_smul (g : G) (a : F) (X : M) :
    cubicAdjoint g (a • X)=a • cubicAdjoint g X := by
  simp [cubicAdjoint,cubicGLAdjoint]

theorem cubicAdjoint_trace (g : G) (X : M) : (cubicAdjoint g X).trace=X.trace :=
  Matrix.trace_units_conj _ _

theorem cubicAdjoint_det (g : G) (X : M) : (cubicAdjoint g X).det=X.det :=
  Matrix.det_units_conj _ _

theorem cubicAdjoint_map {E : Type} [Field E] (φ : F →+* E)
    (g : G) (X : M) :
    (cubicAdjoint g X).map φ = cubicAdjoint (ProjGenLinGroup.map φ g) (X.map φ) := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [cubicAdjoint_mk,ProjGenLinGroup.map_mk,cubicAdjoint_mk]
  simp [cubicGLAdjoint,Matrix.map_mul,←map_inv]

theorem cubicAdjoint_continuous [TopologicalSpace F] [IsTopologicalRing F]
    (X : Matrix (Fin 3) (Fin 3) F) :
    Continuous (fun g : PGL(Fin 3,F)=>cubicAdjoint g X) := by
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  change Continuous (fun g : GL (Fin 3) F=>cubicAdjoint (ProjGenLinGroup.mk g) X)
  simp_rw [cubicAdjoint_mk,cubicGLAdjoint]
  exact (Units.continuous_val.mul continuous_const).mul (Units.continuous_val.comp continuous_inv)

theorem cubicAdjoint_eq_one_of_all (g : PGL(Fin 3,F))
    (h : ∀ X : Matrix (Fin 3) (Fin 3) F,cubicAdjoint g X=X) : g=1 := by
  obtain ⟨a,rfl⟩ := ProjGenLinGroup.mk_surjective g
  change QuotientGroup.mk a=1
  apply (QuotientGroup.eq_one_iff a).mpr
  rw [Subgroup.mem_center_iff]
  intro b
  have he := h b.val
  rw [cubicAdjoint_mk,cubicGLAdjoint] at he
  have he' := congrArg (· * a.val) he
  rw [Matrix.mul_assoc (a.val*b.val),show (a⁻¹).val*a.val=1 from a.inv_val,Matrix.mul_one] at he'
  apply Units.ext
  exact he'.symm

theorem cubicAdjoint_eq_one_of_units (g : PGL(Fin 3,F))
    (h : ∀ i j : Fin 3,cubicAdjoint g (Matrix.single i j 1)=Matrix.single i j 1) : g=1 := by
  apply cubicAdjoint_eq_one_of_all
  intro X
  have he (i j : Fin 3) : cubicAdjoint g (Matrix.single i j (X i j))=Matrix.single i j (X i j) := by
    have hs : Matrix.single i j (X i j)=X i j • Matrix.single i j 1 := by
      ext r s
      simp [Matrix.single_apply]
    rw [hs,cubicAdjoint_smul,h]
  calc
    cubicAdjoint g X=cubicAdjoint g (∑ i,∑ j, Matrix.single i j (X i j)) :=
      congrArg (cubicAdjoint g) (Matrix.matrix_eq_sum_single X)
    _ = ∑ i,∑ j,cubicAdjoint g (Matrix.single i j (X i j)) := by
      simp only [cubicAdjoint,cubicGLAdjoint,Matrix.mul_sum,Matrix.sum_mul]
    _ = X := by simp_rw [he]; exact Matrix.sum_sum_single _

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localCubicU_adjoint_integral (g : LocalCubicPGL v) (hg : g∈localCubicU v)
    (X : Matrix (Fin 3) (Fin 3) (LocalField v)) (hX : ∀ i j,localValuation v (X i j)≤1) :
    ∀ i j,localValuation v (cubicAdjoint g.unop X i j)≤1 := by
  have hm : g∈Set.range (localCubicIntegralMap v) := by
    rw [localCubicIntegralMap_range]
    exact hg
  obtain ⟨a,ha⟩ := hm
  rw [←ha]
  change ∀ i j,localValuation v (cubicAdjoint
    (ProjGenLinGroup.mk (GeneralLinearGroup.map (LocalIntegers v).subtype a)) X i j)≤1
  rw [cubicAdjoint_mk]
  let Y : Matrix (Fin 3) (Fin 3) (LocalIntegers v) := fun i j=>⟨X i j,hX i j⟩
  have he : cubicGLAdjoint (GeneralLinearGroup.map (LocalIntegers v).subtype a) X=
      (a.val*Y*(a⁻¹).val).map (LocalIntegers v).subtype := by
    simp only [cubicGLAdjoint,Matrix.map_mul,←map_inv]
    rfl
  rw [he]
  exact fun i j=>((a.val*Y*(a⁻¹).val) i j).property


end SelmerRank
namespace SelmerRank
variable {F : Type} [Field F] {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem cubicAdjoint_single (G : GL (Fin 3) F) (i j r s : Fin 3) :
    cubicAdjoint (ProjGenLinGroup.mk G) (Matrix.single i j 1) r s =
      G.val r i * (G⁻¹).val j s := by
  rw [cubicAdjoint_mk,cubicGLAdjoint,Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same,mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]
  · simp

theorem localCubicU_mem_of_both (G : GL (Fin 3) (LocalField v))
    (h : ∀ i j,localValuation v (G.val i j) ≤ 1)
    (h' : ∀ i j,localValuation v ((G⁻¹).val i j) ≤ 1) :
    op (ProjGenLinGroup.mk G) ∈ localCubicU v := by
  let A : Matrix (Fin 3) (Fin 3) (LocalIntegers v) := fun i j => ⟨G.val i j,h i j⟩
  let B : Matrix (Fin 3) (Fin 3) (LocalIntegers v) := fun i j => ⟨(G⁻¹).val i j,h' i j⟩
  have he (C D : Matrix (Fin 3) (Fin 3) (LocalIntegers v))
      (hh : C.map (LocalIntegers v).subtype * D.map (LocalIntegers v).subtype = 1) : C*D=1 := by
    rw [←Matrix.map_mul] at hh
    have hh' : (C*D).map (LocalIntegers v).subtype = (1 : Matrix (Fin 3) (Fin 3)
        (LocalIntegers v)).map (LocalIntegers v).subtype := by
      rw [hh]
      simp
    exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun hh' i) j)
  let U : GL (Fin 3) (LocalIntegers v) := ⟨A,B,he A B G.val_inv,he B A G.inv_val⟩
  have hh : GeneralLinearGroup.map (LocalIntegers v).subtype U=G := Units.ext rfl
  rw [←SetLike.mem_coe,←localCubicIntegralMap_range]
  exact ⟨U,by rw [localCubicIntegralMap,hh]⟩

theorem localCubicU_iff_adjoint (g : LocalCubicPGL v) :
    g ∈ localCubicU v ↔ ∀ i j r s,
      localValuation v (cubicAdjoint g.unop (Matrix.single i j 1) r s) ≤ 1 := by
  have hX (i j a b : Fin 3) : localValuation v ((Matrix.single i j (1:LocalField v)) a b)≤1 := by
    simp only [Matrix.single_apply]
    split_ifs <;> simp
  constructor
  · exact fun hg i j => localCubicU_adjoint_integral v g hg _ (hX i j)
  · intro h
    obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective g.unop
    let norm := fun p : Fin 3 × Fin 3 => localValuation v (A.val p.1 p.2)
    obtain ⟨⟨r,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ norm Finset.univ_nonempty
    have hmax (j k : Fin 3) : localValuation v (A.val j k) ≤ localValuation v (A.val r i) :=
      hm (j,k) (Finset.mem_univ _)
    have hn : A.val r i ≠ 0 := by
      intro hz
      have hzero : A.val = 0 := by
        apply Matrix.ext
        intro j k
        have hh := hmax j k
        rw [hz,map_zero,nonpos_iff_eq_zero] at hh
        exact (localValuation v).zero_iff.mp hh
      exact A.det_ne_zero (by rw [hzero,Matrix.det_zero])
    let t : (LocalField v)ˣ := Units.mk0 (A.val r i) hn
    let H := A * GeneralLinearGroup.scalar (Fin 3) t⁻¹
    have he : ProjGenLinGroup.mk H = g.unop := by
      rw [←hA,eq_comm]
      exact ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨t⁻¹,rfl⟩
    rw [←show op (ProjGenLinGroup.mk H) = g from unop_injective he]
    apply localCubicU_mem_of_both
    · intro j k
      simp only [H,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
        Matrix.mul_diagonal,Units.val_inv_eq_inv_val,map_mul,map_inv₀]
      rw [←div_eq_mul_inv]
      exact (div_le_one₀ ((localValuation v).pos_iff.mpr hn)).mpr (hmax j k)
    · intro j k
      have hh := h i j r k
      rw [←hA,cubicAdjoint_single] at hh
      simp only [H,_root_.mul_inv_rev,←map_inv,inv_inv,Units.val_mul,
        GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_mul]
      exact hh

end SelmerRank

