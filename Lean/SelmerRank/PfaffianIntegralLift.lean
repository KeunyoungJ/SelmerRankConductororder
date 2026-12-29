import SelmerRank.PfaffianIntegralChart
import SelmerRank.PfaffianWeilCoords
import SelmerRank.QuarticLocalChartMeasureFormula
import SelmerRank.QuarticLocalUPartition

/-! Identification with the actual integral compact subgroup. Its
first reduction labels the charts and higher reductions label cells. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
set_option Elab.async false
noncomputable section
open NumberField Matrix MeasureTheory Set
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.PfaffianIntegralLift
open PfaffianIntegralGroup PfaffianIntegralChart PfaffianWeilLocal
open QuadricIntegralChart (clear)

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "k" => LocalResidue v
local notation "r" => IsLocalRing.residue (LocalIntegers v)

abbrev G := PfaffianIntegralGroup.Quot O
abbrev U := groupU v
abbrev Index := PfaffianIntegralGroup.Quot k

theorem integral_kernel (g : Kernel O) : mapKernel (O).subtype g ∈ kerU v :=
  ⟨⟨g.val.1,rfl⟩,⟨g.val.2,rfl⟩⟩

theorem integral_kernel_injective : Function.Injective (mapKernel (O).subtype) := by
  have hi (n : ℕ) : Function.Injective (GeneralLinearGroup.map (n:=Fin n) (O).subtype) := by
    intro a b h
    apply Units.ext
    apply Matrix.ext
    intro i l
    exact Subtype.ext (congrArg (fun z => z.val i l) h)
  intro g h he
  apply Subtype.ext
  exact Prod.ext (hi _ (congrArg (fun z => z.val.1) he)) (hi _ (congrArg (fun z => z.val.2) he))

theorem integral_kernel_surjective (g : Kernel F) (hg : g ∈ kerU v) :
    ∃ h : Kernel O, mapKernel (O).subtype h = g := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hg
  have he : mapPair (O).subtype (a,b) = g.val := Prod.ext ha hb
  exact ⟨correct (a,b),by rw [map_correct,he,correct_kernel]⟩

theorem integral_injective : Function.Injective (reduce (O).subtype) := by
  intro x y h
  obtain ⟨g,rfl⟩ := project_surjective x
  obtain ⟨u,rfl⟩ := project_surjective y
  rw [reduce_project,reduce_project] at h
  obtain ⟨t,ht⟩ := project_eq.mp h
  have hm : (mapKernel (O).subtype g)⁻¹ * mapKernel (O).subtype u ∈ kerU v :=
    (kerU v).mul_mem ((kerU v).inv_mem (integral_kernel v g)) (integral_kernel v u)
  rw [ht,inv_mul_cancel_left] at hm
  have hu := (central_integral v t).mp hm
  rw [← SetLike.mem_coe,← PfaffianWeilLocal.unit_range] at hu
  obtain ⟨s,rfl⟩ := hu
  apply project_eq.mpr
  refine ⟨s,integral_kernel_injective v ?_⟩
  rw [map_mul,map_central]
  exact ht

theorem integral_range : (reduce (O).subtype).range = groupU v := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨g,rfl⟩ := project_surjective x
    exact ⟨mapKernel (O).subtype g,integral_kernel v g,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨h,rfl⟩ := integral_kernel_surjective v g hg
    exact ⟨project h,rfl⟩

def integral : G v ≃* U v :=
  (MonoidHom.ofInjective (integral_injective v)).trans
    (MulEquiv.subgroupCongr (integral_range v))

theorem integral_val (g : G v) : (integral v g).val = reduce (O).subtype g := rfl

theorem residue_unit (x : O) (h : IsUnit (r x)) : IsUnit x :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h.ne_zero

theorem residue_surjective : Function.Surjective (reduce r) :=
  reduce_surjective r (residue_unit v) IsLocalRing.residue_surjective

def rep (a : Index v) : G v := (residue_surjective v a).choose

theorem rep_spec (a : Index v) : reduce r (rep v a) = a := (residue_surjective v a).choose_spec

instance finiteIndex : Finite (Index v) := by
  let : Fintype k := Fintype.ofFinite _
  infer_instance

def domain : Set (Fin 48 → O) := localVectorResidueField v 48 ⁻¹' {0}

def castVec (x : Fin 48 → O) : Fin 48 → F := (O).subtype ∘ x

theorem castVec_openEmbedding : Topology.IsOpenEmbedding (castVec v) :=
  Topology.IsOpenEmbedding.piMap (fun _ : Fin 48 => (localRing_isOpen v).isOpenEmbedding_subtypeVal)

def D : Set (Fin 48 → F) := castVec v '' domain v

theorem domain_clopen : IsClopen (domain v) :=
  quarticPreimage_isClopen_of_open_fibers (localVectorResidueField_fiber_open v 48) _

theorem D_open : IsOpen (D v) :=
  (castVec_openEmbedding v).isOpenMap _ (domain_clopen v).isOpen

theorem D_compact : IsCompact (D v) :=
  (domain_clopen v).isClosed.isCompact.image (castVec_openEmbedding v).continuous

theorem D_mass : localFieldVectorHaar v 48 (D v) = ENNReal.ofReal (1/primeNorm v^48) := by
  have he : localFieldVectorHaar v 48 (D v) = localVectorHaar v 48 (domain v) :=
    localFieldVectorHaar_image v 48 (domain v) (domain_clopen v).isClosed.isCompact
  rw [he,←localVectorResidueField_fiber_mass v 48 0,Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem domain_valid (t : domain v) : Valid t.val :=
  valid_of_reduce r (residue_unit v) t.val t.property

def coords (a : Index v) (t : domain v) : G v :=
  rep v a * point t.val (domain_valid v t)

theorem reduce_coords (a : Index v) (t : domain v) :
    reduce r (coords v a t) = a := by
  rw [coords,map_mul,rep_spec,(reduce_one r _ _).mpr t.property,mul_one]

def chartMap (z : Index v × domain v) : U v :=
  integral v (coords v z.1 z.2)

theorem chartMap_bijective : Function.Bijective (chartMap v) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ he
    have h : coords v a x = coords v b y := (integral v).injective he
    have hab := congrArg (reduce r) h
    rw [reduce_coords,reduce_coords] at hab
    subst b
    have ht := mul_left_cancel (show rep v a * point x.val (domain_valid v x) =
      rep v a * point y.val (domain_valid v y) from h)
    exact Prod.ext rfl (Subtype.ext (point_injective _ _ _ _ ht))
  · intro u
    obtain ⟨g,rfl⟩ := (integral v).surjective u
    let a := reduce r g
    have h : reduce r ((rep v a)⁻¹ * g) = 1 := by
      rw [map_mul,map_inv,rep_spec]
      exact inv_mul_cancel _
    obtain ⟨t,ht,h₀,he⟩ := near_coverage r (residue_unit v) _ h
    refine ⟨(a,⟨t,h₀⟩),?_⟩
    change integral v (rep v a * point t ht) = integral v g
    rw [he,mul_inv_cancel_left]

def chartEquiv : Index v × domain v ≃ U v := Equiv.ofBijective _ (chartMap_bijective v)

theorem D_volume_sum :
    (Nat.card (Index v):ℝ≥0∞) * localFieldVectorHaar v 48 (D v) =
      ENNReal.ofReal (representationGoodFactor (primeNorm v) 5) := by
  have he : representationGoodFactor (primeNorm v) 5 =
      (Nat.card (Index v):ℝ) * (1/primeNorm v^48) := by
    have hq : (Nat.card k:ℝ) = primeNorm v := by rw [localResidueField_card]; rfl
    rw [←hq,mul_one_div]
    exact (@PfaffianWeilGroup.local_factor k _ _).symm
  rw [he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,D_mass]

theorem chartMap_val (a : Index v) (t : domain v) :
    (chartMap v (a,t)).val = reduce (O).subtype (rep v a) *
      project (correct (mapPair (O).subtype (PfaffianIntegralChart.pair t.val (domain_valid v t)))) := by
  rw [chartMap,integral_val,coords,map_mul,point,reduce_project,map_correct]

theorem tangent_continuous : Continuous (fun t : domain v => tangent t.val) := by
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem clear_continuous {n : ℕ} [NeZero n] :
    Continuous (clear (R:=O) (n:=n)) := by
  apply continuous_matrix
  intro i j
  simp only [clear,Matrix.sub_apply,Matrix.single_apply]
  split_ifs <;> fun_prop

theorem GL_continuous {n : ℕ} (g : domain v → GL (Fin n) O)
    (hg : Continuous fun t => (g t).val) : Continuous g := by
  let : CompactSpace (Matrix (Fin n) (Fin n) O) := by
    change CompactSpace (Fin n → Fin n → O)
    infer_instance
  let : CompactSpace (GL (Fin n) O) := by
    change CompactSpace (Matrix (Fin n) (Fin n) O)ˣ
    infer_instance
  have he : Topology.IsEmbedding (fun a : GL (Fin n) O => a.val) :=
    (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding
  exact he.continuous_iff.mpr hg

theorem pair_continuous :
    Continuous (fun t : domain v => mapPair (O).subtype
      (PfaffianIntegralChart.pair t.val (domain_valid v t))) := by
  have h (n : ℕ) : Continuous (GeneralLinearGroup.map (n:=Fin n) (O).subtype) :=
    Continuous.generalLinearGroup_map continuous_subtype_val
  have ha : Continuous (fun t : domain v => A t.val) :=
    continuous_const.add (clear_continuous v |>.comp (tangent_continuous v).fst)
  have hb : Continuous (fun t : domain v => B t.val) :=
    continuous_const.add (clear_continuous v |>.comp (tangent_continuous v).snd)
  exact ((h 5).comp (GL_continuous v (fun t => (PfaffianIntegralChart.pair t.val (domain_valid v t)).1) hb)).prodMk
    ((h 5).comp (GL_continuous v (fun t => (PfaffianIntegralChart.pair t.val (domain_valid v t)).2) ha))

theorem character_continuous : Continuous (character (R:=F)) := by
  have hd : Continuous (fun g : PairGL F => (character g).val) :=
    (((Units.continuous_val.comp continuous_fst).matrix_det).pow 2).mul
      (Units.continuous_val.comp continuous_snd).matrix_det
  refine Units.continuous_iff.mpr ⟨hd,?_⟩
  simpa only [Function.comp_def,map_inv] using hd.comp continuous_inv

theorem correct_continuous : Continuous (correct (R:=F)) := by
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
  exact (PfaffianWeilCoords.continuous_split.comp (character_continuous v).inv).mul continuous_id

theorem chartMap_continuous (a : Index v) :
    Continuous (fun t : domain v => chartMap v (a,t)) := by
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
  simp only [Function.comp_def,chartMap_val]
  have h : Continuous (project (R:=F)) := QuotientGroup.continuous_mk
  exact continuous_const.mul (h.comp ((correct_continuous v).comp (pair_continuous v)))

end SelmerRank.PfaffianIntegralLift
