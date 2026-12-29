import SelmerRank.QuarticLocalUCharts
import SelmerRank.QuarticProjectiveTrace
import SelmerRank.LocalOrdersDensity
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localQuarticIntegralMap_scaled_entries (g h : GL (Fin 2) (LocalIntegers v))
    (he : localQuarticIntegralMap v g=localQuarticIntegralMap v h) :
    ∃ z : LocalField v, ∀ i j, z*(g.val i j:LocalField v)=(h.val i j:LocalField v) := by
  obtain ⟨z,hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (op_injective he)
  refine ⟨z,fun i j=>?_⟩
  have e := congrArg (fun g : GL (Fin 2) (LocalField v)=>g i j) hz
  rw [generalLinear_right_scalar_entry,GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply] at e
  exact e

theorem localQuarticIntegralMap_eq_of_normalized (g h : GL (Fin 2) (LocalIntegers v))
    (he : localQuarticIntegralMap v g=localQuarticIntegralMap v h)
    (i j : Fin 2) (hg : g.val i j=1) (hh : h.val i j=1) : g.val=h.val := by
  obtain ⟨z,hz⟩ := localQuarticIntegralMap_scaled_entries v _ _ he
  have hz1 := hz i j
  rw [hg,hh] at hz1
  change z*1=1 at hz1
  rw [mul_one] at hz1
  apply Matrix.ext
  intro a b
  have he' := hz a b
  rw [hz1,one_mul] at he'
  exact Subtype.ext he'

theorem quarticLocalUChartMap_disjoint (x : quarticLocalChart0 v) (y : quarticLocalChart1 v) :
    quarticLocalUChartMap v (.inl x)≠quarticLocalUChartMap v (.inr y) := by
  intro h
  obtain ⟨z,hz⟩ := localQuarticIntegralMap_scaled_entries v (quarticLocalChart0GL v x)
    (quarticLocalChart1GL v y) (congrArg Subtype.val h)
  have h₁ := hz 1 1
  change z*1=(y.val 2:LocalField v) at h₁
  rw [mul_one] at h₁
  have h₂ := hz 1 0
  change z*(x.val 2:LocalField v)=1 at h₂
  rw [h₁] at h₂
  have hmul : y.val 2*x.val 2=1 := Subtype.ext h₂
  have hc : IsLocalRing.residue (LocalIntegers v) (y.val 2)=0 := y.property.2
  have hm := congrArg (IsLocalRing.residue (LocalIntegers v)) hmul
  rw [map_mul,hc,zero_mul,map_one] at hm
  exact zero_ne_one hm

theorem quarticLocalUChartMap_injective : Function.Injective (quarticLocalUChartMap v) := by
  rintro (x|x) (y|y) h
  · have he := localQuarticIntegralMap_eq_of_normalized v (quarticLocalChart0GL v x)
      (quarticLocalChart0GL v y) (congrArg Subtype.val h) 1 1 rfl rfl
    apply congrArg Sum.inl
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg (fun M=>M 0 0) he
    · exact congrArg (fun M=>M 0 1) he
    · exact congrArg (fun M=>M 1 0) he
  · exact (quarticLocalUChartMap_disjoint v x y h).elim
  · exact (quarticLocalUChartMap_disjoint v y x h.symm).elim
  · have he := localQuarticIntegralMap_eq_of_normalized v (quarticLocalChart1GL v x)
      (quarticLocalChart1GL v y) (congrArg Subtype.val h) 1 0 rfl rfl
    apply congrArg Sum.inr
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg (fun M=>M 0 1) he
    · exact congrArg (fun M=>M 0 0) he
    · exact congrArg (fun M=>M 1 1) he

theorem quarticProjectiveSpaceT2 : T2Space (LocalQuarticPGL v) := by
  let G := GL (Fin 2) (LocalField v)
  let : IsClosed (Subgroup.center G : Set G) := by
    change IsClosed (Set.center G)
    rw [←Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : T1Space (PGL(Fin 2,LocalField v)) :=
    inferInstanceAs (T1Space (G ⧸ Subgroup.center G))
  infer_instance

local instance quarticUChartsCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

def quarticLocalUChartDepth : ℕ := localNatOrder v 2+1

theorem quarticLocalTrace_ne_zero (g h : GL (Fin 2) (LocalIntegers v))
    (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (he : g.val.map (Ideal.Quotient.mk (localResidueIdeal v n)) =
      h.val.map (Ideal.Quotient.mk (localResidueIdeal v n))) :
    (GeneralLinearGroup.map (LocalIntegers v).subtype (g*h⁻¹)).val.trace≠0 := by
  let π := Ideal.Quotient.mk (localResidueIdeal v n)
  have hm : (g*h⁻¹).val.map π=1 := by
    change (g.val*h.inv).map π=1
    change g.val.map π=h.val.map π at he
    rw [Matrix.map_mul,he,←Matrix.map_mul,h.val_inv,Matrix.map_one π (map_zero π) (map_one π)]
  have htr : π ((g*h⁻¹).val.trace)=π 2 := by
    rw [Matrix.trace_fin_two,map_add]
    change ((g*h⁻¹).val.map π) 0 0+((g*h⁻¹).val.map π) 1 1=π 2
    rw [hm,map_ofNat,Matrix.one_apply_eq,Matrix.one_apply_eq,one_add_one_eq_two]
  intro h0
  have ht : (g*h⁻¹).val.trace=0 := by
    rw [Matrix.trace_fin_two] at h0 ⊢
    exact Subtype.ext h0
  rw [ht,map_zero] at htr
  have hh := (localResidueIdeal_iff v n 2).mp (Ideal.Quotient.eq_zero_iff_mem.mp htr.symm)
  rcases hh with hz|hl
  · have e := congrArg (LocalIntegers v).subtype hz
    rw [map_ofNat,map_zero] at e
    exact two_ne_zero e
  · exact (Nat.not_succ_le_self _) (hn.trans hl)

theorem localQuarticIntegralMap_eq_of_smul (g h : GL (Fin 2) (LocalIntegers v))
    (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (he : g.val.map (Ideal.Quotient.mk (localResidueIdeal v n)) =
      h.val.map (Ideal.Quotient.mk (localResidueIdeal v n)))
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular)
    (hsm : localQuarticIntegralMap v g • f=localQuarticIntegralMap v h • f) :
    localQuarticIntegralMap v g=localQuarticIntegralMap v h := by
  let a := GeneralLinearGroup.map (LocalIntegers v).subtype (g*h⁻¹)
  have hrel : op (ProjGenLinGroup.mk a)=(localQuarticIntegralMap v h)⁻¹*localQuarticIntegralMap v g := by
    unfold a localQuarticIntegralMap
    rw [map_mul,map_inv,map_mul,map_inv,op_mul,op_inv]
  let s : MulAction.stabilizer (LocalQuarticPGL v) f := ⟨op (ProjGenLinGroup.mk a),by
    change op (ProjGenLinGroup.mk a) • f=f
    rw [hrel,mul_smul,hsm,inv_smul_smul]⟩
  have hs : (ProjGenLinGroup.mk a)^2=1 := by
    rw [pow_two]
    exact congrArg (fun q : MulAction.stabilizer (LocalQuarticPGL v) f=>q.val.unop)
      (quarticProjectiveStabilizer_sq_one f hf s)
  have ha := projectiveGL_eq_one_of_trace_sq_one a (quarticLocalTrace_ne_zero v g h n hn he) hs
  rw [ha,op_one] at hrel
  exact (inv_mul_eq_one.mp hrel.symm).symm

theorem quarticPreimage_isClopen_of_open_fibers {X Y : Type} [TopologicalSpace X]
    {p : X→Y} (hp : ∀ y,IsOpen (p ⁻¹' {y})) (S : Set Y) : IsClopen (p ⁻¹' S) := by
  have ho := IsLocallyConstant.iff_isOpen_fiber.mpr hp
  exact ⟨isOpen_compl_iff.mp (ho Sᶜ),ho S⟩

theorem localVectorResidueField_fiber_open (n : ℕ) (a : Fin n→LocalResidue v) :
    IsOpen (localVectorResidueField v n ⁻¹' {a}) := by
  have he : localVectorResidueField v n ⁻¹' {a}=Set.pi Set.univ
      (fun i=>IsLocalRing.residue (LocalIntegers v) ⁻¹' {a i}) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact funext_iff
  rw [he]
  apply isOpen_set_pi Set.finite_univ
  intro i _
  obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective (R:=LocalIntegers v) (a i)
  have he' : IsLocalRing.residue (LocalIntegers v) ⁻¹' {a i}=
      Ideal.Quotient.mk (localResidueIdeal v 1) ⁻¹' {Ideal.Quotient.mk (localResidueIdeal v 1) x} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff,←hx,Ideal.Quotient.eq,localResidueIdeal_one]
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff]
  rw [he']
  exact localResidue_fiber_open v 1 _

theorem quarticLocalChart0_isClopen : IsClopen (quarticLocalChart0 v) :=
  quarticPreimage_isClopen_of_open_fibers (localVectorResidueField_fiber_open v 3) _

theorem quarticLocalChart1_isClopen : IsClopen (quarticLocalChart1 v) :=
  quarticPreimage_isClopen_of_open_fibers (localVectorResidueField_fiber_open v 3) _

theorem quarticLocalChart0_isCompact : IsCompact (quarticLocalChart0 v) :=
  (quarticLocalChart0_isClopen v).isClosed.isCompact

theorem quarticLocalChart1_isCompact : IsCompact (quarticLocalChart1 v) :=
  (quarticLocalChart1_isClopen v).isClosed.isCompact

theorem quarticLocalIntegralGL_isEmbedding :
    Topology.IsEmbedding (fun g : GL (Fin 2) (LocalIntegers v)=>g.val) := by
  let : CompactSpace (Matrix (Fin 2) (Fin 2) (LocalIntegers v)) := by
    change CompactSpace (Fin 2→Fin 2→LocalIntegers v)
    infer_instance
  let : CompactSpace (GL (Fin 2) (LocalIntegers v)) := by
    change CompactSpace (Matrix (Fin 2) (Fin 2) (LocalIntegers v))ˣ
    infer_instance
  exact (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding

theorem quarticLocalChart0GL_continuous : Continuous (quarticLocalChart0GL v) := by
  apply (quarticLocalIntegralGL_isEmbedding v).continuous_iff.mpr
  change Continuous (fun x : quarticLocalChart0 v=>quarticChartMatrix0 x.val)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarticChartMatrix0]
  all_goals first | exact continuous_const | exact (continuous_apply _).comp continuous_subtype_val

theorem quarticLocalChart1GL_continuous : Continuous (quarticLocalChart1GL v) := by
  apply (quarticLocalIntegralGL_isEmbedding v).continuous_iff.mpr
  change Continuous (fun x : quarticLocalChart1 v=>quarticChartMatrix1 x.val)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarticChartMatrix1]
  all_goals first | exact continuous_const | exact (continuous_apply _).comp continuous_subtype_val

theorem quarticLocalUChartMap_continuous : Continuous (quarticLocalUChartMap v) := by
  have hm : Continuous (GeneralLinearGroup.map (n:=Fin 2) (LocalIntegers v).subtype) :=
    Continuous.generalLinearGroup_map continuous_subtype_val
  have hc : Continuous (localQuarticIntegralMap v) :=
    (MulOpposite.opHomeomorph.continuous).comp (projectiveGL_mk_continuous.comp hm)
  exact (hc.comp ((quarticLocalChart0GL_continuous v).sumElim
    (quarticLocalChart1GL_continuous v))).subtype_mk _

def quarticLocalUChartHomeomorph :
    (quarticLocalChart0 v⊕quarticLocalChart1 v) ≃ₜ localQuarticU v := by
  let := quarticProjectiveSpaceT2 v
  let := isCompact_iff_compactSpace.mp (quarticLocalChart0_isCompact v)
  let := isCompact_iff_compactSpace.mp (quarticLocalChart1_isCompact v)
  exact (quarticLocalUChartMap_continuous v).homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective _ ⟨quarticLocalUChartMap_injective v,quarticLocalUChartMap_surjective v⟩)

@[simp] theorem quarticLocalUChartHomeomorph_apply (x : quarticLocalChart0 v⊕quarticLocalChart1 v) :
    quarticLocalUChartHomeomorph v x=quarticLocalUChartMap v x := rfl

theorem quarticLocalResidue_isLocallyConstant (n : ℕ) :
    IsLocallyConstant (localVectorResidue v 3 n) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro b
  have he : localVectorResidue v 3 n ⁻¹' {b}=Set.pi Set.univ
      (fun i=>Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {b i}) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact funext_iff
  rw [he]
  exact isOpen_set_pi Set.finite_univ (fun i _=>localResidue_fiber_open v n (b i))

abbrev QuarticLocalUChartResidue (n : ℕ) := Fin 3→LocalIntegers v ⧸ localResidueIdeal v n
abbrev QuarticLocalUChartIndex (n : ℕ) := QuarticLocalUChartResidue v n⊕QuarticLocalUChartResidue v n

theorem quarticLocalUChartIndex_finite (n : ℕ) : Finite (QuarticLocalUChartIndex v n) := by
  let := localResidueQuotient_finite v n
  infer_instance

def quarticLocalUChartCode (n : ℕ) (x : quarticLocalChart0 v⊕quarticLocalChart1 v) :
    QuarticLocalUChartIndex v n :=
  Sum.map (fun x=>localVectorResidue v 3 n x.val) (fun x=>localVectorResidue v 3 n x.val) x

theorem quarticLocalUChartCode_isLocallyConstant (n : ℕ) :
    IsLocallyConstant (quarticLocalUChartCode v n) := by
  intro S
  apply isOpen_sum_iff.mpr
  have ho := quarticLocalResidue_isLocallyConstant v n
  exact ⟨(ho (Sum.inl ⁻¹' S)).preimage continuous_subtype_val,
    (ho (Sum.inr ⁻¹' S)).preimage continuous_subtype_val⟩

def quarticLocalUChartGL (x : quarticLocalChart0 v⊕quarticLocalChart1 v) :
    GL (Fin 2) (LocalIntegers v) :=
  Sum.elim (quarticLocalChart0GL v) (quarticLocalChart1GL v) x

theorem quarticLocalUChartGL_map_eq (n : ℕ) (x y : quarticLocalChart0 v⊕quarticLocalChart1 v)
    (h : quarticLocalUChartCode v n x=quarticLocalUChartCode v n y) :
    (quarticLocalUChartGL v x).val.map (Ideal.Quotient.mk (localResidueIdeal v n))=
    (quarticLocalUChartGL v y).val.map (Ideal.Quotient.mk (localResidueIdeal v n)) := by
  let π := Ideal.Quotient.mk (localResidueIdeal v n)
  rcases x with (x|x) <;> rcases y with (y|y)
  · have hh : ∀ i,π (x.val i)=π (y.val i) := congrFun (Sum.inl.inj h)
    change (quarticChartMatrix0 x.val).map π=(quarticChartMatrix0 y.val).map π
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [quarticChartMatrix0,hh]
  · contradiction
  · contradiction
  · have hh : ∀ i,π (x.val i)=π (y.val i) := congrFun (Sum.inr.inj h)
    change (quarticChartMatrix1 x.val).map π=(quarticChartMatrix1 y.val).map π
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [quarticChartMatrix1,hh]

theorem quarticLocalUChartMap_eq_of_smul (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (x y : quarticLocalChart0 v⊕quarticLocalChart1 v)
    (hc : quarticLocalUChartCode v n x=quarticLocalUChartCode v n y)
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular)
    (h : (quarticLocalUChartMap v x).val • f=(quarticLocalUChartMap v y).val • f) : x=y := by
  apply quarticLocalUChartMap_injective v
  apply Subtype.ext
  exact localQuarticIntegralMap_eq_of_smul v _ _ n hn (quarticLocalUChartGL_map_eq v n x y hc) f hf h

def quarticLocalUCode (n : ℕ) : localQuarticU v→QuarticLocalUChartIndex v n :=
  quarticLocalUChartCode v n ∘ (quarticLocalUChartHomeomorph v).symm

@[simp] theorem quarticLocalUCode_apply_chart (n : ℕ) (x : quarticLocalChart0 v⊕quarticLocalChart1 v) :
    quarticLocalUCode v n (quarticLocalUChartMap v x)=quarticLocalUChartCode v n x := by
  change quarticLocalUChartCode v n ((quarticLocalUChartHomeomorph v).symm
    (quarticLocalUChartHomeomorph v x))=_
  rw [Homeomorph.symm_apply_apply]

theorem quarticLocalUCode_isLocallyConstant (n : ℕ) :
    IsLocallyConstant (quarticLocalUCode v n) :=
  (quarticLocalUChartCode_isLocallyConstant v n).comp_continuous
    (quarticLocalUChartHomeomorph v).symm.continuous

theorem quarticLocalUCode_smul_injOn (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular) (a : QuarticLocalUChartIndex v n) :
    Set.InjOn (fun u : localQuarticU v=>u.val • f) (quarticLocalUCode v n ⁻¹' {a}) := by
  intro u hu w hw h
  obtain ⟨x,rfl⟩ := quarticLocalUChartMap_surjective v u
  obtain ⟨y,rfl⟩ := quarticLocalUChartMap_surjective v w
  have hc : quarticLocalUCode v n (quarticLocalUChartMap v x)=
      quarticLocalUCode v n (quarticLocalUChartMap v y) := Eq.trans hu (Eq.symm hw)
  rw [quarticLocalUCode_apply_chart,quarticLocalUCode_apply_chart] at hc
  exact congrArg _ (quarticLocalUChartMap_eq_of_smul v n hn x y hc f hf h)

abbrev QuarticLocalUIndex (n : ℕ) := Set.range (quarticLocalUCode v n)

theorem quarticLocalUIndex_finite (n : ℕ) : Finite (QuarticLocalUIndex v n) := by
  let := quarticLocalUChartIndex_finite v n
  unfold QuarticLocalUIndex
  infer_instance

def quarticLocalUPiece (n : ℕ) (a : QuarticLocalUIndex v n) : Set (localQuarticU v) :=
  quarticLocalUCode v n ⁻¹' {a.val}

theorem quarticLocalUPiece_partition (n : ℕ) :
    (⋃ a,quarticLocalUPiece v n a)=Set.univ ∧
    Pairwise (Function.onFun Disjoint (quarticLocalUPiece v n)) ∧
    ∀ a,(quarticLocalUPiece v n a).Nonempty ∧ IsClopen (quarticLocalUPiece v n a) ∧
      IsCompact (quarticLocalUPiece v n a) := by
  refine ⟨?_,?_,?_⟩
  · apply Set.eq_univ_of_forall
    intro u
    exact Set.mem_iUnion.mpr ⟨⟨_,Set.mem_range_self u⟩,rfl⟩
  · intro a b h
    exact (Set.disjoint_singleton.mpr (fun he=>h (Subtype.ext he))).preimage _
  · intro a
    have hc := (quarticLocalUCode_isLocallyConstant v n).isClopen_fiber a.val
    let := isCompact_iff_compactSpace.mp (quarticLocalChart0_isCompact v)
    let := isCompact_iff_compactSpace.mp (quarticLocalChart1_isCompact v)
    let := (quarticLocalUChartHomeomorph v).compactSpace
    exact ⟨a.property,hc,hc.isClosed.isCompact⟩

theorem quarticLocalUPiece_smul_injOn (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular)
    (a : QuarticLocalUIndex v (quarticLocalUChartDepth v)) :
    Set.InjOn (fun u : localQuarticU v=>u.val • f)
      (quarticLocalUPiece v (quarticLocalUChartDepth v) a) :=
  quarticLocalUCode_smul_injOn v _ le_rfl f hf a.val

theorem quarticLocalChart0_transform (x : quarticLocalChart0 v)
    (f : BinaryQuartic (LocalField v)) :
    (quarticLocalUChartMap v (.inl x)).val • f=
      f.transform ((quarticChartMatrix0 x.val).map (LocalIntegers v).subtype) :=
  quarticProjective_smul_mk f (GeneralLinearGroup.map (LocalIntegers v).subtype
    (quarticLocalChart0GL v x))

theorem quarticLocalChart0_transform_injOn (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular) (a : QuarticLocalUChartResidue v n) :
    Set.InjOn (fun x=>f.transform ((quarticChartMatrix0 x).map (LocalIntegers v).subtype))
      (quarticLocalChart0 v ∩ localVectorResidue v 3 n ⁻¹' {a}) := by
  intro x hx y hy h
  have hc : localVectorResidue v 3 n x=localVectorResidue v 3 n y := Eq.trans hx.2 (Eq.symm hy.2)
  have he := quarticLocalUChartMap_eq_of_smul v n hn
    (.inl ⟨x,hx.1⟩) (.inl ⟨y,hy.1⟩) (congrArg Sum.inl hc) f hf (by
      rw [quarticLocalChart0_transform,quarticLocalChart0_transform]
      exact h)
  exact congrArg Subtype.val (Sum.inl.inj he)

theorem quarticLocalChart1_transform (x : quarticLocalChart1 v)
    (f : BinaryQuartic (LocalField v)) :
    (quarticLocalUChartMap v (.inr x)).val • f=
      f.transform ((quarticChartMatrix1 x.val).map (LocalIntegers v).subtype) :=
  quarticProjective_smul_mk f (GeneralLinearGroup.map (LocalIntegers v).subtype
    (quarticLocalChart1GL v x))

theorem quarticLocalChart1_transform_injOn (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular) (a : QuarticLocalUChartResidue v n) :
    Set.InjOn (fun x=>f.transform ((quarticChartMatrix1 x).map (LocalIntegers v).subtype))
      (quarticLocalChart1 v ∩ localVectorResidue v 3 n ⁻¹' {a}) := by
  intro x hx y hy h
  have hc : localVectorResidue v 3 n x=localVectorResidue v 3 n y := Eq.trans hx.2 (Eq.symm hy.2)
  have he := quarticLocalUChartMap_eq_of_smul v n hn
    (.inr ⟨x,hx.1⟩) (.inr ⟨y,hy.1⟩) (congrArg Sum.inr hc) f hf (by
      rw [quarticLocalChart1_transform,quarticLocalChart1_transform]
      exact h)
  exact congrArg Subtype.val (Sum.inr.inj he)

theorem quarticLocalChart_fiber_subset (n : ℕ) (hn : 1≤n)
    (S : Set (Fin 3→LocalResidue v)) (x : Fin 3→LocalIntegers v)
    (hx : x∈localVectorResidueField v 3 ⁻¹' S) :
    localVectorResidue v 3 n ⁻¹' {localVectorResidue v 3 n x} ⊆ localVectorResidueField v 3 ⁻¹' S := by
  intro y hy
  have he : localVectorResidueField v 3 y=localVectorResidueField v 3 x := by
    funext i
    change IsLocalRing.residue (LocalIntegers v) (y i)=IsLocalRing.residue (LocalIntegers v) (x i)
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
    exact localResidueIdeal_mono v hn (Ideal.Quotient.eq.mp (congrFun hy i))
  rwa [Set.mem_preimage,he]

def quarticLocalChartResidues (n : ℕ) (S : Set (Fin 3→LocalResidue v)) :
    Set (QuarticLocalUChartResidue v n) :=
  localVectorResidue v 3 n '' (localVectorResidueField v 3 ⁻¹' S)

theorem quarticLocalChartResidues_finite (n : ℕ) (S : Set (Fin 3→LocalResidue v)) :
    Finite (quarticLocalChartResidues v n S) := by
  let := localResidueQuotient_finite v n
  infer_instance

theorem quarticLocalChartResidues_partition (n : ℕ) (hn : 1≤n) (S : Set (Fin 3→LocalResidue v)) :
    (⋃ a : quarticLocalChartResidues v n S,localVectorResidue v 3 n ⁻¹' {a.val})=
      localVectorResidueField v 3 ⁻¹' S ∧
    Pairwise (Function.onFun Disjoint (fun a : quarticLocalChartResidues v n S=>
      localVectorResidue v 3 n ⁻¹' {a.val})) ∧
    ∀ a : quarticLocalChartResidues v n S,
      (localVectorResidue v 3 n ⁻¹' {a.val}).Nonempty ∧
      IsClopen (localVectorResidue v 3 n ⁻¹' {a.val}) ∧
      IsCompact (localVectorResidue v 3 n ⁻¹' {a.val}) ∧
      (localVectorHaar v 3).real (localVectorResidue v 3 n ⁻¹' {a.val})=1/primeNorm v^(n*3) := by
  refine ⟨Set.Subset.antisymm ?_ ?_,?_,?_⟩
  · apply Set.iUnion_subset
    rintro ⟨a,x,hx,rfl⟩
    exact quarticLocalChart_fiber_subset v n hn S x hx
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨_,x,hx,rfl⟩,rfl⟩
  · intro a b h
    exact (Set.disjoint_singleton.mpr (fun he=>h (Subtype.ext he))).preimage _
  · intro a
    have hc := (quarticLocalResidue_isLocallyConstant v n).isClopen_fiber a.val
    exact ⟨localVectorResidue_surjective v 3 n a.val,hc,hc.isClosed.isCompact,
      localVectorResidue_fiber_mass v 3 n a.val⟩

theorem quarticLocalChart0_transform_injOn_fiber (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular)
    (a : quarticLocalChartResidues v n quarticResidueChart0) :
    Set.InjOn (fun x=>f.transform ((quarticChartMatrix0 x).map (LocalIntegers v).subtype))
      (localVectorResidue v 3 n ⁻¹' {a.val}) := by
  rcases a with ⟨a,x,hx,rfl⟩
  apply (quarticLocalChart0_transform_injOn v n hn f hf _).mono
  exact Set.subset_inter
    (quarticLocalChart_fiber_subset v n ((Nat.succ_le_succ (Nat.zero_le _)).trans hn) _ x hx)
    (Set.Subset.refl _)

theorem quarticLocalChart1_transform_injOn_fiber (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular)
    (a : quarticLocalChartResidues v n quarticResidueChart1) :
    Set.InjOn (fun x=>f.transform ((quarticChartMatrix1 x).map (LocalIntegers v).subtype))
      (localVectorResidue v 3 n ⁻¹' {a.val}) := by
  rcases a with ⟨a,x,hx,rfl⟩
  apply (quarticLocalChart1_transform_injOn v n hn f hf _).mono
  exact Set.subset_inter
    (quarticLocalChart_fiber_subset v n ((Nat.succ_le_succ (Nat.zero_le _)).trans hn) _ x hx)
    (Set.Subset.refl _)

theorem quarticLocalChartResidues_mass (n : ℕ) (hn : 1≤n) (S : Set (Fin 3→LocalResidue v)) :
    (localVectorHaar v 3).real (localVectorResidueField v 3 ⁻¹' S)=
      Nat.card (quarticLocalChartResidues v n S)/primeNorm v^(n*3) := by
  let := quarticLocalChartResidues_finite v n S
  let := Fintype.ofFinite (quarticLocalChartResidues v n S)
  obtain ⟨he,hd,hp⟩ := quarticLocalChartResidues_partition v n hn S
  rw [←he,MeasureTheory.measureReal_iUnion_fintype hd
    (fun a=>(hp a).2.1.isOpen.measurableSet)]
  simp only [localVectorResidue_fiber_mass,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Nat.card_eq_fintype_card,mul_one_div]

theorem quarticLocalChartResidues_mass_sum (n : ℕ) (hn : 1≤n) :
    ((Nat.card (quarticLocalChartResidues v n quarticResidueChart0):ℝ)+
      Nat.card (quarticLocalChartResidues v n quarticResidueChart1))/primeNorm v^(n*3)=
      1-(primeNorm v)⁻¹^2 := by
  rw [add_div,←quarticLocalChartResidues_mass v n hn,←quarticLocalChartResidues_mass v n hn]
  exact quarticLocalChart_volume_sum v

end SelmerRank


