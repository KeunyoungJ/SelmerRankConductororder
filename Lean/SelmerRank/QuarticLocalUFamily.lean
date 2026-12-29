import SelmerRank.QuarticLocalUPartition
import SelmerRank.QuarticLocalFieldHaar
import SelmerRank.QuarticCosetCharts
import SelmerRank.QuarticChartFamily

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option Elab.async false
noncomputable section
open Matrix NumberField MeasureTheory
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticChartResidueSet (b : Bool) : Set (Fin 3→LocalResidue v) :=
  if b then quarticResidueChart1 else quarticResidueChart0

def quarticLocalUFieldVector (y : Fin 3→LocalIntegers v) : Fin 3→LocalField v := fun i=>y i

theorem quarticLocalUFieldVector_isOpenEmbedding :
    Topology.IsOpenEmbedding (quarticLocalUFieldVector v) :=
  Topology.IsOpenEmbedding.piMap (fun _ : Fin 3=>(localRing_isOpen v).isOpenEmbedding_subtypeVal)

def quarticLocalUFieldBall (n : ℕ) (a : QuarticLocalUChartResidue v n) : Set (Fin 3→LocalField v) :=
  quarticLocalUFieldVector v '' (localVectorResidue v 3 n ⁻¹' {a})

theorem quarticLocalUFieldBall_open_compact (n : ℕ) (a : QuarticLocalUChartResidue v n) :
    IsOpen (quarticLocalUFieldBall v n a) ∧ IsCompact (quarticLocalUFieldBall v n a) := by
  have he := quarticLocalUFieldVector_isOpenEmbedding v
  have hc := (quarticLocalResidue_isLocallyConstant v n).isClopen_fiber a
  exact ⟨he.isOpenMap _ hc.isOpen,hc.isClosed.isCompact.image he.continuous⟩

theorem quarticLocalUFieldBall_mass (n : ℕ) (a : QuarticLocalUChartResidue v n) :
    (localFieldVectorHaar v 3).real (quarticLocalUFieldBall v n a)=1/primeNorm v^(n*3) := by
  let B := quarticLocalUFieldBall v n a
  have he := quarticLocalUFieldVector_isOpenEmbedding v
  have hm : MeasurableSet B := (quarticLocalUFieldBall_open_compact v n a).1.measurableSet
  have hs : B⊆Set.pi Set.univ (fun _=>(LocalIntegers v : Set (LocalField v))) := by
    rintro _ ⟨x,_,rfl⟩ i _
    exact (x i).property
  have eqm : (localVectorHaar v 3).map (quarticLocalUFieldVector v)=
      (localFieldVectorHaar v 3).restrict (Set.pi Set.univ (fun _=>(LocalIntegers v : Set (LocalField v)))) :=
    localFieldVectorHaar_map v 3
  have h := congrArg (fun μ : Measure (Fin 3→LocalField v)=>μ B) eqm
  change (localVectorHaar v 3).map (quarticLocalUFieldVector v) B=(_ : Measure (Fin 3→LocalField v)) B at h
  rw [Measure.map_apply he.continuous.measurable hm,Measure.restrict_apply hm,Set.inter_eq_left.mpr hs] at h
  have ep : quarticLocalUFieldVector v ⁻¹' B=localVectorResidue v 3 n ⁻¹' {a} :=
    Set.preimage_image_eq _ he.injective
  rw [ep] at h
  change ((localFieldVectorHaar v 3) B).toReal=_
  rw [←h]
  exact localVectorResidue_fiber_mass v 3 n a

def quarticLocalUFieldMatrix (b : Bool) (x : Fin 3→LocalField v) :
    Matrix (Fin 2) (Fin 2) (LocalField v) :=
  quarticProjectiveChartMatrix (x 0) (x 1) (x 2)*quarticChartSwap v b

theorem quarticLocalUFieldMatrix_apply0 (x : Fin 3→LocalIntegers v) :
    quarticLocalUFieldMatrix v false (quarticLocalUFieldVector v x)=
      (quarticChartMatrix0 x).map (LocalIntegers v).subtype := by
  rw [quarticLocalUFieldMatrix,quarticChartSwap,ite_eq_right (by decide),Matrix.mul_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem quarticLocalUFieldMatrix_apply1 (x : Fin 3→LocalIntegers v) :
    quarticLocalUFieldMatrix v true (quarticLocalUFieldVector v x)=
      (quarticChartMatrix1 x).map (LocalIntegers v).subtype := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [quarticLocalUFieldMatrix,quarticChartSwap,quarticChartMatrix1,Matrix.mul_apply,
      Fin.sum_univ_two,quarticProjectiveChartMatrix,quarticLocalUFieldVector]

theorem quarticLocalUFieldMatrix_transform_injOn (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (b : Bool) (a : quarticLocalChartResidues v n (quarticChartResidueSet v b))
    (f : BinaryQuartic (LocalField v)) (hf : f.nonsingular) :
    Set.InjOn (fun x=>f.transform (quarticLocalUFieldMatrix v b x))
      (quarticLocalUFieldBall v n a.val) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  apply congrArg (quarticLocalUFieldVector v)
  cases b
  · simp only [quarticLocalUFieldMatrix_apply0] at h
    exact quarticLocalChart0_transform_injOn_fiber v n hn f hf a hx hy h
  · simp only [quarticLocalUFieldMatrix_apply1] at h
    exact quarticLocalChart1_transform_injOn_fiber v n hn f hf a hx hy h

theorem quarticLocalUFieldMatrix_integral (n : ℕ) (hn : 1≤n)
    (b : Bool) (a : quarticLocalChartResidues v n (quarticChartResidueSet v b))
    (x : Fin 3→LocalField v) (hx : x∈quarticLocalUFieldBall v n a.val) :
    localGL2 v (quarticLocalUFieldMatrix v b x) := by
  rcases a with ⟨a,y,hy,rfl⟩
  obtain ⟨z,hz,rfl⟩ := hx
  have he := quarticLocalChart_fiber_subset v n hn (quarticChartResidueSet v b) y hy hz
  cases b
  · rw [quarticLocalUFieldMatrix_apply0]
    exact localGL_of_integral v _ (quarticLocalChart0_det_unit v ⟨z,he⟩)
  · rw [quarticLocalUFieldMatrix_apply1]
    exact localGL_of_integral v _ (quarticLocalChart1_det_unit v ⟨z,he⟩)

theorem quarticLocalUFieldBall_den (n : ℕ) (hn : 1≤n)
    (b : Bool) (a : quarticLocalChartResidues v n (quarticChartResidueSet v b))
    (x : QuarticChartAxis→LocalField v) (hx : x ∘ Sum.inl∈quarticLocalUFieldBall v n a.val) :
    localValuation v (quarticChartDen x)=1 ∧ quarticChartDen x≠0 := by
  have hh := (quarticLocalUFieldMatrix_integral v n hn b a _ hx).2
  rw [quarticLocalUFieldMatrix,Matrix.det_mul,map_mul,(quarticChartSwap_integral v b).2,mul_one,
    quarticProjectiveChartMatrix,Matrix.det_fin_two_of,mul_one] at hh
  change localValuation v (quarticChartDen x)=1 at hh
  refine ⟨hh,fun h=>?_⟩
  rw [h,map_zero] at hh
  exact zero_ne_one hh

def quarticLocalUFamilyDomain (n : ℕ) (a : QuarticLocalUChartResidue v n)
    (T : Set (Fin 2→LocalField v)) : Set (QuarticChartAxis→LocalField v) :=
  {x | x ∘ Sum.inl∈quarticLocalUFieldBall v n a ∧ x ∘ Sum.inr∈T}

theorem quarticLocalUFamilyDomain_open (n : ℕ) (a : QuarticLocalUChartResidue v n)
    (T : Set (Fin 2→LocalField v)) (hT : IsOpen T) : IsOpen (quarticLocalUFamilyDomain v n a T) := by
  change IsOpen (((fun x : QuarticChartAxis→LocalField v=>x ∘ Sum.inl) ⁻¹' quarticLocalUFieldBall v n a) ∩
    ((fun x : QuarticChartAxis→LocalField v=>x ∘ Sum.inr) ⁻¹' T))
  exact ((quarticLocalUFieldBall_open_compact v n a).1.preimage (by fun_prop)).inter
    (hT.preimage (by fun_prop))

theorem quarticLocalUFamily_injOn (n : ℕ) (hn : quarticLocalUChartDepth v≤n)
    (b : Bool) (a : quarticLocalChartResidues v n (quarticChartResidueSet v b))
    (m : QuarticChartFamily (LocalField v)) (G : Matrix (Fin 2) (Fin 2) (LocalField v))
    (hG : G.det≠0) (T : Set (Fin 2→LocalField v)) (hi : Set.InjOn m.parameters T)
    (hns : ∀ s∈T,(m.model (QuarticChartFamily.center s)).nonsingular) :
    Set.InjOn (m.chart G (quarticChartSwap v b)) (quarticLocalUFamilyDomain v n a.val T) := by
  intro x hx y hy h
  have hn' : 1≤n := (Nat.succ_le_succ (Nat.zero_le _)).trans hn
  have hH := localGL2_det_ne_zero v (quarticChartSwap_integral v b)
  have hs : x ∘ Sum.inr=y ∘ Sum.inr := by
    apply hi hx.2 hy.2
    rw [←m.invariants x G _ hG hH (quarticLocalUFieldBall_den v n hn' b a x hx.1).2,
      ←m.invariants y G _ hG hH (quarticLocalUFieldBall_den v n hn' b a y hy.1).2,h]
  have hm : m.model y=m.model x := by rw [←m.model_center y,←hs,m.model_center]
  let f := (m.model x).transform G
  have hf : f.nonsingular := by
    apply ((m.model x).normalized_transform G hG).2.2.mpr
    rw [←m.model_center x]
    exact hns _ hx.2
  have hl : x ∘ Sum.inl=y ∘ Sum.inl := by
    apply quarticLocalUFieldMatrix_transform_injOn v n hn b a f hf hx.1 hy.1
    have he := congrArg (fun z : QuarticChartAxis→LocalField v=>
      BinaryQuartic.ofCoeffs (z ∘ quarticChartAugmentIndex.symm)) h
    simp only [QuarticChartFamily.chart,quarticFullChartApply,hm,Function.comp_assoc,
      Equiv.self_comp_symm,Function.comp_id,BinaryQuartic.ofCoeffs_coeffs] at he
    exact he
  funext i
  cases i with
  | inl i => exact congrFun hl i
  | inr i => exact congrFun hs i

theorem quarticLocalUFamilyDomain_compact (n : ℕ) (a : QuarticLocalUChartResidue v n)
    (T : Set (Fin 2→LocalField v)) (hT : IsCompact T) :
    IsCompact (quarticLocalUFamilyDomain v n a T) := by
  let e := Homeomorph.sumPiEquivProdPi (Fin 3) (Fin 2) (fun _=>LocalField v)
  exact e.isCompact_preimage.mpr ((quarticLocalUFieldBall_open_compact v n a).2.prod hT)

theorem quarticLocalUFamilyDomain_measurable (n : ℕ) (a : QuarticLocalUChartResidue v n)
    (T : Set (Fin 2→LocalField v)) (hT : MeasurableSet T) :
    MeasurableSet (quarticLocalUFamilyDomain v n a T) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : QuarticChartAxis=>LocalField v)
  exact (((quarticLocalUFieldBall_open_compact v n a).1.measurableSet).prod hT).preimage e.measurable

theorem quarticLocalUFamilyDomain_mass (n : ℕ) (a : QuarticLocalUChartResidue v n)
    (T : Set (Fin 2→LocalField v)) :
    (Measure.pi (fun _ : QuarticChartAxis=>localFieldHaar v)).real (quarticLocalUFamilyDomain v n a T)=
      (1/primeNorm v^(n*3))*(localFieldVectorHaar v 2).real T := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : QuarticChartAxis=>LocalField v)
  let μ := Measure.pi (fun _ : QuarticChartAxis=>localFieldHaar v)
  have hm : μ.map e=(localFieldVectorHaar v 3).prod (localFieldVectorHaar v 2) :=
    (measurePreserving_sumPiEquivProdPi (X:=fun _ : QuarticChartAxis=>LocalField v)
      (fun _=>localFieldHaar v)).map_eq
  have h := congrArg (fun m : Measure ((Fin 3→LocalField v)×(Fin 2→LocalField v))=>
    m (quarticLocalUFieldBall v n a ×ˢ T)) hm
  rw [MeasurableEquiv.map_apply,Measure.prod_prod] at h
  change μ (quarticLocalUFamilyDomain v n a T)=_ at h
  rw [←quarticLocalUFieldBall_mass v n a,Measure.real_def,Measure.real_def,Measure.real_def]
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

end SelmerRank


