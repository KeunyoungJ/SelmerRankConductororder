import SelmerRank.CubicArchVolume
import SelmerRank.CubicLocalProjective
import SelmerRank.CubicDescent
import SelmerRank.QuarticLocalChartMeasureFormula
import SelmerRank.QuarticLocalUPartition
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Compact open charts for the projective action on ternary cubics.
We lift each residue projectivity once. In the principal congruence subgroup
the (2,2) entry is a unit, so the common chart is I + tangent(t), with all
eight coordinates in the maximal ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
noncomputable section
open Matrix MulOpposite MeasureTheory Set NumberField
open scoped Classical NumberField MatrixGroups ENNReal

namespace SelmerRank.CubicLocalCharts
open CubicArchVolume

variable {R S : Type} [CommRing R] [CommRing S]

theorem scalar_entry (g : GL (Fin 3) R) (a : Rˣ) (i j : Fin 3) :
    (g*GeneralLinearGroup.scalar (Fin 3) a).val i j = a.val*g.val i j := by
  simp [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.mul_apply,Matrix.scalar_apply,
    Matrix.diagonal_apply,mul_comm]

theorem map_injective (φ : R →+* S) (hi : Function.Injective φ) :
    Function.Injective (ProjGenLinGroup.map (n:=Fin 3) φ) := by
  have hj : Function.Injective (GeneralLinearGroup.map (n:=Fin 3) φ) := by
    intro A B h
    exact Units.ext (Matrix.ext fun i j => hi (congrArg (fun g : GL (Fin 3) S => g.val i j) h))
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [ProjGenLinGroup.map_mk,ProjGenLinGroup.mk_eq_one,Subgroup.mem_center_iff] at hx
  rw [ProjGenLinGroup.mk_eq_one,Subgroup.mem_center_iff]
  intro h
  apply hj
  rw [map_mul,map_mul]
  exact hx _

theorem card_proj_mul (k : Type) [Field k] :
    Nat.card (PGL(Fin 3,k))*Nat.card kˣ = Nat.card (GL (Fin 3) k) := by
  have hi : Function.Injective (GeneralLinearGroup.scalar (Fin 3) (R:=k)) := by
    intro a b he
    have h := congrArg (fun g : GL (Fin 3) k => g.val 0 0) he
    exact Units.ext (by simpa [GeneralLinearGroup.coe_scalar] using h)
  have hc := Subgroup.card_mul_index (Subgroup.center (GL (Fin 3) k))
  have he : Nat.card (GeneralLinearGroup.scalar (Fin 3) (R:=k)).range = Nat.card kˣ :=
    Nat.card_congr (Equiv.ofInjective _ hi).symm
  rw [Subgroup.index_eq_card,GeneralLinearGroup.center_eq_range_scalar,he] at hc
  rw [mul_comm]
  change Nat.card kˣ*Nat.card (GL (Fin 3) k ⧸ Subgroup.center (GL (Fin 3) k)) = _
  rw [GeneralLinearGroup.center_eq_range_scalar]
  exact hc


theorem card_proj_volume (k : Type) [Field k] [Fintype k] :
    let q := (Fintype.card k : ℝ)
    (Nat.card (PGL(Fin 3,k)) : ℝ) * (1/q^8) = (1-q⁻¹^2)*(1-q⁻¹^3) := by
  dsimp only
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have hp : 1 < (Fintype.card k : ℝ) := by exact_mod_cast hq
  have h0 : 0 < (Fintype.card k : ℝ) := by positivity
  have he := congrArg (fun n : ℕ => (n:ℝ)) (card_proj_mul k)
  rw [card_GL_field,Fin.prod_univ_three,Nat.card_units,Nat.card_eq_fintype_card (α:=k)] at he
  have h1 := Nat.pow_le_pow_right (by omega : 0<Fintype.card k) (by decide : 1≤3)
  have h2 := Nat.pow_le_pow_right (by omega : 0<Fintype.card k) (by decide : 2≤3)
  have h3 := Nat.pow_le_pow_right (by omega : 0<Fintype.card k) (by decide : 0≤3)
  rw [pow_one] at h1
  rw [pow_zero] at h3
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 by rfl,Nat.cast_mul,
    Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_sub h3,Nat.cast_sub hq.le,Nat.cast_pow,
    Nat.cast_one,pow_zero,pow_one] at he
  field_simp
  apply mul_right_cancel₀ (sub_ne_zero.mpr hp.ne')
  linear_combination he

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "k" => LocalResidue v
local notation "r" => IsLocalRing.residue (LocalIntegers v)
abbrev Index := PGL(Fin 3,k)

instance finiteIndex : Finite (Index v) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

theorem lift_exists (a : Index v) :
    ∃ h : GL (Fin 3) O, ProjGenLinGroup.mk (GeneralLinearGroup.map r h) = a := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective a
  choose A hA using fun i j => IsLocalRing.residue_surjective (R:=O) (g.val i j)
  let M : Matrix (Fin 3) (Fin 3) O := Matrix.of A
  have he : M.map r = g.val := Matrix.ext hA
  have hd : IsUnit M.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    change (M.map r).det ≠ 0
    rw [he]
    exact g.det_ne_zero
  exact ⟨GeneralLinearGroup.mk'' M hd,congrArg ProjGenLinGroup.mk (Units.ext he)⟩

def rep (a : Index v) := (lift_exists v a).choose

theorem rep_spec (a : Index v) :
    ProjGenLinGroup.mk (GeneralLinearGroup.map r (rep v a)) = a := (lift_exists v a).choose_spec

def H (a : Index v) : GL (Fin 3) F := GeneralLinearGroup.map (O).subtype (rep v a)

def domain : Set (Fin 8 → O) := localVectorResidueField v 8 ⁻¹' {0}

def castVec (x : Fin 8 → O) : Fin 8 → F := (O).subtype ∘ x

theorem castVec_openEmbedding : Topology.IsOpenEmbedding (castVec v) :=
  Topology.IsOpenEmbedding.piMap (fun _ : Fin 8 => (localRing_isOpen v).isOpenEmbedding_subtypeVal)

def D : Set (Fin 8 → F) := castVec v '' domain v

theorem domain_clopen : IsClopen (domain v) :=
  quarticPreimage_isClopen_of_open_fibers (localVectorResidueField_fiber_open v 8) _

theorem D_open : IsOpen (D v) :=
  (castVec_openEmbedding v).isOpenMap _ (domain_clopen v).isOpen

theorem D_compact : IsCompact (D v) :=
  (domain_clopen v).isClosed.isCompact.image (castVec_openEmbedding v).continuous

theorem D_mass : localFieldVectorHaar v 8 (D v) = ENNReal.ofReal (1/primeNorm v^8) := by
  have he : localFieldVectorHaar v 8 (D v) = localVectorHaar v 8 (domain v) :=
    localFieldVectorHaar_image v 8 (domain v) (domain_clopen v).isClosed.isCompact
  rw [he,←localVectorResidueField_fiber_mass v 8 0,Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem domain_map (t : domain v) : (mat t.val).map r = 1 := by
  rw [mat_map,show r ∘ t.val = 0 from t.property,mat_zero]

theorem domain_unit (t : domain v) : IsUnit (mat t.val).det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  change ((mat t.val).map r).det ≠ 0
  rw [domain_map,det_one]
  exact one_ne_zero

def integralGL (t : domain v) : GL (Fin 3) O := GeneralLinearGroup.mk'' _ (domain_unit v t)

theorem D_det (t : Fin 8 → F) (ht : t ∈ D v) : ‖(mat t).det‖ = 1 := by
  obtain ⟨x,hx,rfl⟩ := ht
  apply Valued.toNormedField.norm_eq_one_iff.mpr
  change localValuation v (mat ((O).subtype ∘ x)).det = 1
  rw [←mat_map]
  exact (localGL_of_integral v (mat x) (domain_unit v ⟨x,hx⟩)).2

theorem D_volume_sum :
    (Nat.card (Index v):ℝ) * (localFieldVectorHaar v 8).real (D v) =
      (1-(primeNorm v)⁻¹^2)*(1-(primeNorm v)⁻¹^3) := by
  let : Fintype k := Fintype.ofFinite _
  have hp := primeNorm_pos v
  rw [Measure.real_def,D_mass,ENNReal.toReal_ofReal (by positivity)]
  have hq : (Fintype.card k : ℝ) = primeNorm v := by
    rw [←Nat.card_eq_fintype_card,localResidueField_card]
    rfl
  rw [←hq]
  exact card_proj_volume k

theorem D_volume_sum_ennreal :
    (Nat.card (Index v):ℝ≥0∞) * localFieldVectorHaar v 8 (D v) =
      ENNReal.ofReal ((1-(primeNorm v)⁻¹^2)*(1-(primeNorm v)⁻¹^3)) := by
  rw [←D_volume_sum,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    Measure.real_def,ENNReal.ofReal_toReal (D_compact v).measure_lt_top.ne]

/-- The same eight coordinates over a ring, including the valuation ring. -/
def coords (M : Matrix (Fin 3) (Fin 3) R) (i : Fin 8) : R :=
  M (slot i).1 (slot i).2 - (1 : Matrix (Fin 3) (Fin 3) R) (slot i).1 (slot i).2

theorem mat_coords (M : Matrix (Fin 3) (Fin 3) R) (h : M 2 2 = 1) :
    mat (coords M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,tangent,coords,slot,Matrix.one_apply,h]

theorem coords_mat (t : Fin 8 → R) : coords (mat t) = t := by
  funext i
  fin_cases i <;> simp [mat,tangent,coords,slot,Matrix.one_apply]

theorem mat_inj : Function.Injective (mat (R:=R)) := Function.LeftInverse.injective coords_mat

theorem normalize (M : GL (Fin 3) O)
    (hm : ProjGenLinGroup.mk (GeneralLinearGroup.map r M) = 1) :
    ∃ t : domain v, ProjGenLinGroup.mk (integralGL v t) = ProjGenLinGroup.mk M := by
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar] at hm
  obtain ⟨u,hu⟩ := hm
  have h22 : r (M.val 2 2) = u.val := by
    have h := congrArg (fun A : GL (Fin 3) k => A.val 2 2) hu.symm
    simpa [GeneralLinearGroup.coe_scalar] using h
  obtain ⟨b,hb⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (h22.trans_ne u.ne_zero)
  let N := M * GeneralLinearGroup.scalar (Fin 3) b⁻¹
  have hN : N.val 2 2 = 1 := by
    rw [show N = _ from rfl,scalar_entry,←hb]
    exact b.inv_mul
  have hb' : Units.map r b = u := Units.ext (by change r b.val = _; rw [hb,h22])
  have hred : N.val.map r = 1 := by
    change (GeneralLinearGroup.map r N).val = _
    rw [show N = _ from rfl,map_mul,←hu,GeneralLinearGroup.map_scalar,map_inv,hb',
      map_inv,mul_inv_cancel,Units.val_one]
  have hx : coords N.val ∈ domain v := by
    change r ∘ coords N.val = 0
    apply mat_inj
    rw [←mat_map,mat_coords _ hN,hred,mat_zero]
  refine ⟨⟨_,hx⟩,?_⟩
  have he : integralGL v ⟨_,hx⟩ = N := Units.ext (mat_coords _ hN)
  rw [he,show N = _ from rfl,map_mul,ProjGenLinGroup.mk_scalar,mul_one]

theorem integralGL_injective : Function.Injective
    (fun t : domain v => ProjGenLinGroup.mk (integralGL v t)) := by
  intro x y he
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have h := congrArg (fun g : GL (Fin 3) O => g.val 2 2) hu
  rw [scalar_entry] at h
  have h1 (t : domain v) : (integralGL v t).val 2 2 = 1 := by
    change mat t.val 2 2 = 1
    simp [mat,tangent]
  rw [h1,h1,mul_one] at h
  rw [show u = 1 from Units.ext h,map_one,mul_one] at hu
  exact Subtype.ext (mat_inj (congrArg Units.val hu))

def chartGL (a : Index v) (t : domain v) : GL (Fin 3) O := integralGL v t * rep v a

def chartMap (x : Index v × domain v) : localCubicU v :=
  ⟨localCubicIntegralMap v (chartGL v x.1 x.2),by
    rw [←SetLike.mem_coe,←localCubicIntegralMap_range]
    exact Set.mem_range_self _⟩

theorem chartMap_reduction (a : Index v) (t : domain v) :
    ProjGenLinGroup.map r (ProjGenLinGroup.mk (chartGL v a t)) = a := by
  have he : GeneralLinearGroup.map r (integralGL v t) = 1 := Units.ext (domain_map v t)
  rw [ProjGenLinGroup.map_mk,chartGL,map_mul,he,one_mul,rep_spec]

theorem chartMap_bijective : Function.Bijective (chartMap v) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ he
    have h : ProjGenLinGroup.mk (chartGL v a x) = ProjGenLinGroup.mk (chartGL v b y) :=
      map_injective (O).subtype Subtype.val_injective (op_injective (congrArg Subtype.val he))
    have hab := congrArg (ProjGenLinGroup.map r) h
    rw [chartMap_reduction,chartMap_reduction] at hab
    subst b
    rw [chartGL,chartGL,map_mul,map_mul,mul_left_inj] at h
    exact Prod.ext rfl (integralGL_injective v h)
  · intro u
    have hu : u.val ∈ Set.range (localCubicIntegralMap v) := by
      rw [localCubicIntegralMap_range]
      exact u.property
    obtain ⟨M,hM⟩ := hu
    let a := ProjGenLinGroup.mk (GeneralLinearGroup.map r M)
    have hn : ProjGenLinGroup.mk (GeneralLinearGroup.map r (M*(rep v a)⁻¹)) = 1 := by
      rw [map_mul,map_inv,map_mul,map_inv,rep_spec]
      exact mul_inv_cancel _
    obtain ⟨t,ht⟩ := normalize v _ hn
    refine ⟨(a,t),Subtype.ext ?_⟩
    rw [←hM]
    have h : ProjGenLinGroup.mk (chartGL v a t) = ProjGenLinGroup.mk M := by
      rw [chartGL,map_mul,ht,←map_mul,inv_mul_cancel_right]
    exact congrArg (fun z => op (ProjGenLinGroup.map (O).subtype z)) h

def chartEquiv : (Index v × domain v) ≃ localCubicU v :=
  Equiv.ofBijective (chartMap v) (chartMap_bijective v)

theorem chartGL_field (a : Index v) (t : domain v) :
    (GeneralLinearGroup.map (O).subtype (chartGL v a t)).val =
      mat (castVec v t.val) * (H v a).val := by
  rw [chartGL,map_mul,Units.val_mul,castVec,←mat_map]
  rfl

theorem chartMap_smul (a : Index v) (t : domain v) (f : TernaryCubic F) :
    (chartMap v (a,t)).val • f = f.transform (mat (castVec v t.val) * (H v a).val) := by
  change op (ProjGenLinGroup.mk (GeneralLinearGroup.map (O).subtype (chartGL v a t))) • f = _
  rw [cubicProjective_smul_mk,chartGL_field]


theorem projectiveT2 : T2Space (LocalCubicPGL v) := by
  let G := GL (Fin 3) F
  let : IsClosed (Subgroup.center G : Set G) := by
    change IsClosed (Set.center G)
    rw [←Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : T1Space (PGL(Fin 3,F)) := inferInstanceAs (T1Space (G ⧸ Subgroup.center G))
  infer_instance

theorem integralGL_continuous : Continuous (integralGL v) := by
  let : CompactSpace (Matrix (Fin 3) (Fin 3) O) := by
    change CompactSpace (Fin 3 → Fin 3 → O)
    infer_instance
  let : CompactSpace (GL (Fin 3) O) := by
    change CompactSpace (Matrix (Fin 3) (Fin 3) O)ˣ
    infer_instance
  have he : Topology.IsEmbedding (fun g : GL (Fin 3) O => g.val) :=
    (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding
  apply he.continuous_iff.mpr
  change Continuous (fun t : domain v => mat t.val)
  apply continuous_matrix
  intro i j
  have ho (i : Fin 8) : Continuous (fun t : domain v => t.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;> simp [mat,tangent]
  all_goals first | exact continuous_const | exact ho _ | exact continuous_const.add (ho _)

set_option maxHeartbeats 400000 in
theorem chartMap_continuous (a : Index v) :
    Continuous (fun t : domain v => chartMap v (a,t)) := by
  have hm : Continuous (GeneralLinearGroup.map (n:=Fin 3) (O).subtype) :=
    Continuous.generalLinearGroup_map continuous_subtype_val
  have hc : Continuous (localCubicIntegralMap v) :=
    MulOpposite.opHomeomorph.continuous.comp (projectiveGL_mk_continuous.comp hm)
  have hf : Continuous (chartGL v a) := (integralGL_continuous v).mul (continuous_const (y:=rep v a))
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
  exact hc.comp hf

abbrev Residue (n : ℕ) := Fin 8 → O ⧸ localResidueIdeal v n
def residues (n : ℕ) : Set (Residue v n) := localVectorResidue v 8 n '' domain v
abbrev Cell (n : ℕ) := Index v × residues v n

instance finiteResidues (n : ℕ) : Finite (residues v n) := by
  let := localResidueQuotient_finite v n
  infer_instance

def ball (n : ℕ) (a : residues v n) : Set (Fin 8 → O) :=
  localVectorResidue v 8 n ⁻¹' {a.val}

def B (n : ℕ) (a : residues v n) : Set (Fin 8 → F) := castVec v '' ball v n a

theorem ball_subset (n : ℕ) (hn : 1 ≤ n) (a : residues v n) : ball v n a ⊆ domain v := by
  obtain ⟨_,z,hz,rfl⟩ := a
  intro x hx
  change localVectorResidue v 8 n x = localVectorResidue v 8 n z at hx
  have he : localVectorResidueField v 8 x = localVectorResidueField v 8 z := by
    funext i
    change r (x i) = r (z i)
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
    exact localResidueIdeal_mono v hn (Ideal.Quotient.eq.mp (congrFun hx i))
  rwa [domain,Set.mem_preimage,he]

theorem ball_clopen (n : ℕ) (a : residues v n) : IsClopen (ball v n a) := by
  have hl : IsLocallyConstant (localVectorResidue v 8 n) := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro b
    have he : localVectorResidue v 8 n ⁻¹' {b} = Set.pi univ
        (fun i => Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {b i}) := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_pi,mem_univ,true_implies]
      exact funext_iff
    rw [he]
    exact isOpen_set_pi finite_univ (fun i _ => localResidue_fiber_open v n (b i))
  exact hl.isClopen_fiber a.val

theorem B_open (n : ℕ) (a : residues v n) : IsOpen (B v n a) :=
  (castVec_openEmbedding v).isOpenMap _ (ball_clopen v n a).isOpen

theorem B_compact (n : ℕ) (a : residues v n) : IsCompact (B v n a) :=
  (ball_clopen v n a).isClosed.isCompact.image (castVec_openEmbedding v).continuous

theorem B_subset (n : ℕ) (hn : 1 ≤ n) (a : residues v n) : B v n a ⊆ D v :=
  Set.image_mono (ball_subset v n hn a)

theorem B_det (n : ℕ) (hn : 1 ≤ n) (a : residues v n)
    (t : Fin 8 → F) (ht : t ∈ B v n a) : ‖(mat t).det‖ = 1 :=
  D_det v t (B_subset v n hn a ht)

theorem B_mass (n : ℕ) (a : residues v n) :
    localFieldVectorHaar v 8 (B v n a) = ENNReal.ofReal (1/primeNorm v^(n*8)) := by
  have he : localFieldVectorHaar v 8 (B v n a) = localVectorHaar v 8 (ball v n a) :=
    localFieldVectorHaar_image v 8 (ball v n a) (ball_clopen v n a).isClosed.isCompact
  rw [he,←localVectorResidue_fiber_mass v 8 n a.val,Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl


theorem B_partition (n : ℕ) (hn : 1 ≤ n) :
    (⋃ a : residues v n, B v n a) = D v ∧
      Pairwise (Function.onFun Disjoint (B v n)) := by
  constructor
  · apply Set.Subset.antisymm (Set.iUnion_subset (B_subset v n hn))
    rintro _ ⟨t,ht,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨_,t,ht,rfl⟩,t,rfl,rfl⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy := (castVec_openEmbedding v).injective he
    subst y
    exact hab (Subtype.ext ((Eq.symm hx).trans hy))

theorem cell_volume (n : ℕ) (hn : 1 ≤ n) :
    (∑' c : Cell v n, localFieldVectorHaar v 8 (B v n c.2)) =
      ENNReal.ofReal ((1-(primeNorm v)⁻¹^2)*(1-(primeNorm v)⁻¹^3)) := by
  obtain ⟨hu,hp⟩ := B_partition v n hn
  rw [←D_volume_sum_ennreal,←hu,measure_iUnion hp (fun a => (B_open v n a).measurableSet),
    ENNReal.tsum_prod']
  let : Fintype (Index v) := Fintype.ofFinite _
  change (∑' _ : Index v, ∑' a : residues v n, localFieldVectorHaar v 8 (B v n a)) = _
  rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]

def code (n : ℕ) (u : localCubicU v) : Cell v n :=
  let z := (chartEquiv v).symm u
  (z.1,⟨_,z.2.val,z.2.property,rfl⟩)

theorem code_chartMap (n : ℕ) (a : Index v) (t : domain v) :
    code v n (chartMap v (a,t)) = (a,⟨_,t.val,t.property,rfl⟩) := by
  change code v n (chartEquiv v (a,t)) = _
  have he := (chartEquiv v).symm_apply_apply (a,t)
  have h1 := congrArg (fun z : Index v × domain v => z.1) he
  have h2 := congrArg (fun z : Index v × domain v => localVectorResidue v 8 n z.2.val) he
  exact Prod.ext h1 (Subtype.ext h2)

def piece (n : ℕ) (c : Cell v n) : Set (localCubicU v) := code v n ⁻¹' {c}

theorem piece_iff (n : ℕ) (c : Cell v n) (a : Index v) (t : domain v) :
    chartMap v (a,t) ∈ piece v n c ↔ a = c.1 ∧ t.val ∈ ball v n c.2 := by
  rw [piece,mem_preimage,mem_singleton_iff,code_chartMap,Prod.ext_iff,Subtype.ext_iff]
  rfl


theorem piece_compact (n : ℕ) (c : Cell v n) : IsCompact (piece v n c) := by
  let T : Set (domain v) := Subtype.val ⁻¹' ball v n c.2
  have he : piece v n c = (fun t : domain v => chartMap v (c.1,t)) '' T := by
    ext u
    obtain ⟨⟨a,t⟩,rfl⟩ := (chartMap_bijective v).2 u
    rw [piece_iff]
    constructor
    · rintro ⟨ha,h⟩
      subst a
      exact ⟨t,h,rfl⟩
    · rintro ⟨s,hs,he⟩
      have he' := (chartMap_bijective v).1 he
      obtain ⟨ha,ht⟩ := Prod.mk.inj he'
      exact ⟨ha.symm,ht ▸ hs⟩
  let : CompactSpace (domain v) := isCompact_iff_compactSpace.mp (domain_clopen v).isClosed.isCompact
  rw [he]
  exact ((ball_clopen v n c.2).isClosed.preimage continuous_subtype_val).isCompact.image
    (chartMap_continuous v c.1)

theorem piece_clopen (n : ℕ) (c : Cell v n) : IsClopen (piece v n c) := by
  let := projectiveT2 v
  refine ⟨(piece_compact v n c).isClosed,isClosed_compl_iff.mp ?_⟩
  have he : (piece v n c)ᶜ = ⋃ a ∈ ({c}ᶜ : Set (Cell v n)), piece v n a := by
    ext u
    simp [piece]
  rw [he]
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) (fun a _ => (piece_compact v n a).isClosed)

theorem piece_action (n : ℕ) (hn : 1 ≤ n) (c : Cell v n) (f : TernaryCubic F) :
    (fun t => f.transform (mat t * (H v c.1).val)) '' B v n c.2 =
      (fun u : localCubicU v => u.val • f) '' piece v n c := by
  ext g
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    let x : domain v := ⟨t,ball_subset v n hn c.2 ht⟩
    exact ⟨chartMap v (c.1,x),(piece_iff v n c c.1 x).mpr ⟨rfl,ht⟩,chartMap_smul v c.1 x f⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨⟨a,t⟩,rfl⟩ := (chartMap_bijective v).2 u
    obtain ⟨ha,ht⟩ := (piece_iff v n c a t).mp hu
    subst a
    exact ⟨_,⟨_,ht,rfl⟩,(chartMap_smul v c.1 t f).symm⟩

section Rigidity
open CubicFlex
open CubicRational (baseChange baseChange_smul)
variable {L : Type} [Field L] [CharZero L]

/-- A nonidentity translation of the cubic section has trace zero in
every matrix representative. -/
theorem section_trace (A B : L) (hd : 4*A^3+27*B^2 ≠ 0) (g : GL (Fin 3) L)
    (hg : op (ProjGenLinGroup.mk g) • sectionModel A B = sectionModel A B)
    (ht : g.val.trace ≠ 0) : ProjGenLinGroup.mk g = 1 := by
  let s : Stab A B := ⟨op (ProjGenLinGroup.mk g),hg⟩
  obtain ⟨p,hp⟩ := ofFlex_surjective A B hd s
  cases p with
  | none => exact congrArg (fun z => z.val.unop) hp.symm
  | some p =>
    have he : ProjGenLinGroup.mk (lift A B hd p) = ProjGenLinGroup.mk g :=
      congrArg (fun z => z.val.unop) hp
    obtain ⟨u,hu⟩ := scalar_entries _ _ he
    have hm : g.val = u • (lift A B hd p).val := Matrix.ext fun i j => (hu i j).symm
    have hz : (lift A B hd p).val.trace = 0 := by
      change (CubicFlex.trans p.val.1 p.val.2 (sl A p.val.1 p.val.2)).trace = 0
      simp [CubicFlex.trans,Matrix.trace_fin_three]
      ring
    exact False.elim (ht (by rw [hm,Matrix.trace_smul,hz,smul_zero]))

theorem trace_rigid (hI : FisherCubicDiscriminantInvariant v) (f : TernaryCubic L)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) (g : GL (Fin 3) L)
    (hg : op (ProjGenLinGroup.mk g) • f = f) (ht : g.val.trace ≠ 0) :
    ProjGenLinGroup.mk g = 1 := by
  let φ := algebraMap L (AlgebraicClosure L)
  let u := baseChange φ f
  let A := ternaryCubic_c4 u.coordinates / (-48)
  let B' := ternaryCubic_c6 u.coordinates / (-864)
  have ha : ternaryCubic_c4 u.coordinates = -48*A := by unfold A; ring
  have hb : ternaryCubic_c6 u.coordinates = -864*B' := by unfold B'; ring
  have hn : ternaryCubicDiscriminant u.coordinates ≠ 0 := by
    unfold u
    rw [CubicRational.baseChange,TernaryCubic.coordinates_ofCoordinates,
      ←ternaryCubicDiscriminant_map]
    exact (map_ne_zero φ).mpr hd
  have hD : 4*A^3+27*B'^2 ≠ 0 := by
    rw [ternaryCubic_discriminant_invariants,ha,hb,show
      -8*((-48*A)^3-(-864*B')^2) = 221184*(4*A^3+27*B'^2) by ring] at hn
    exact (mul_ne_zero_iff.mp hn).2
  obtain ⟨M,hM⟩ := TernaryCubic.algClosed_section v hI u A B' hD ha hb
  have he : op (ProjGenLinGroup.mk M) • u = sectionModel A B' := by
    rw [cubicProjective_smul_mk]
    exact hM
  let G := GeneralLinearGroup.map φ g
  have hG : op (ProjGenLinGroup.mk G) • u = u := by
    have h := congrArg (baseChange φ) hg
    rw [baseChange_smul,ProjGenLinGroup.map_mk] at h
    exact h
  have hconj : op (ProjGenLinGroup.mk (M⁻¹*G*M)) • sectionModel A B' = sectionModel A B' := by
    rw [map_mul,map_mul,map_inv,op_mul,op_mul,op_inv,mul_smul,mul_smul,←he,inv_smul_smul,hG]
  have htr : (M⁻¹*G*M).val.trace ≠ 0 := by
    rw [Units.val_mul,Units.val_mul,Matrix.trace_units_conj']
    have h : G.val.trace = φ g.val.trace := by
      rw [Matrix.trace_fin_three,Matrix.trace_fin_three,map_add,map_add]
      rfl
    rw [h]
    exact (map_ne_zero φ).mpr ht
  have h := section_trace A B' hD _ hconj htr
  rw [map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul] at h
  apply map_injective φ φ.injective
  rw [map_one,ProjGenLinGroup.map_mk]
  exact mul_right_cancel (h.trans (by simp))

end Rigidity

local instance completionCharZero : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

def depth : ℕ := localNatOrder v 3+1

theorem trace_ne_zero (g h : GL (Fin 3) O)
    (n : ℕ) (hn : depth v ≤ n)
    (he : g.val.map (Ideal.Quotient.mk (localResidueIdeal v n)) =
      h.val.map (Ideal.Quotient.mk (localResidueIdeal v n))) :
    (GeneralLinearGroup.map (O).subtype (g*h⁻¹)).val.trace ≠ 0 := by
  let π := Ideal.Quotient.mk (localResidueIdeal v n)
  have hm : (g*h⁻¹).val.map π = 1 := by
    change (g.val*h.inv).map π = 1
    change g.val.map π = h.val.map π at he
    rw [Matrix.map_mul,he,←Matrix.map_mul,h.val_inv,Matrix.map_one π (map_zero π) (map_one π)]
  have htr : π ((g*h⁻¹).val.trace) = π 3 := by
    rw [Matrix.trace_fin_three,map_add,map_add]
    change ((g*h⁻¹).val.map π) 0 0+((g*h⁻¹).val.map π) 1 1+((g*h⁻¹).val.map π) 2 2 = π 3
    rw [hm,map_ofNat,Matrix.one_apply_eq,Matrix.one_apply_eq,Matrix.one_apply_eq]
    ring
  intro h0
  have ht : (g*h⁻¹).val.trace = 0 := by
    rw [Matrix.trace_fin_three] at h0 ⊢
    exact Subtype.ext h0
  rw [ht,map_zero] at htr
  have hh := (localResidueIdeal_iff v n 3).mp (Ideal.Quotient.eq_zero_iff_mem.mp htr.symm)
  rcases hh with hz|hl
  · have e := congrArg (O).subtype hz
    rw [map_ofNat,map_zero] at e
    exact (by norm_num : (3:F) ≠ 0) e
  · exact (Nat.not_succ_le_self _) (hn.trans hl)

theorem localCubicIntegralMap_eq_of_smul (hI : FisherCubicDiscriminantInvariant v)
    (g h : GL (Fin 3) O) (n : ℕ) (hn : depth v ≤ n)
    (he : g.val.map (Ideal.Quotient.mk (localResidueIdeal v n)) =
      h.val.map (Ideal.Quotient.mk (localResidueIdeal v n)))
    (f : TernaryCubic F) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (hsm : localCubicIntegralMap v g • f = localCubicIntegralMap v h • f) :
    localCubicIntegralMap v g = localCubicIntegralMap v h := by
  let a := GeneralLinearGroup.map (O).subtype (g*h⁻¹)
  have hrel : op (ProjGenLinGroup.mk a) = (localCubicIntegralMap v h)⁻¹*localCubicIntegralMap v g := by
    unfold a localCubicIntegralMap
    rw [map_mul,map_inv,map_mul,map_inv,op_mul,op_inv]
  have ha := trace_rigid v hI f hd a (by rw [hrel,mul_smul,hsm,inv_smul_smul])
    (trace_ne_zero v g h n hn he)
  rw [ha,op_one] at hrel
  exact (inv_mul_eq_one.mp hrel.symm).symm

theorem one_le_of_depth {n : ℕ} (hn : depth v ≤ n) : 1 ≤ n :=
  (Nat.succ_le_succ (Nat.zero_le _)).trans hn

/-- At the common depth v(3)+1, each chart acts freely on every
nonsingular cubic, including at primes above 3. -/
theorem action_injOn (hI : FisherCubicDiscriminantInvariant v) (n : ℕ) (hn : depth v ≤ n)
    (c : Cell v n) (f : TernaryCubic F) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    Set.InjOn (fun t => f.transform (mat t * (H v c.1).val)) (B v n c.2) := by
  have hn' := one_le_of_depth v hn
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  let tx : domain v := ⟨x,ball_subset v n hn' c.2 hx⟩
  let ty : domain v := ⟨y,ball_subset v n hn' c.2 hy⟩
  let π := Ideal.Quotient.mk (localResidueIdeal v n)
  have he' : π ∘ x = π ∘ y := Eq.trans hx (Eq.symm hy)
  have hc : (chartGL v c.1 tx).val.map π = (chartGL v c.1 ty).val.map π := by
    change (mat x * (rep v c.1).val).map π = (mat y * (rep v c.1).val).map π
    rw [Matrix.map_mul,Matrix.map_mul,mat_map,mat_map,he']
  have sm : (chartMap v (c.1,tx)).val • f = (chartMap v (c.1,ty)).val • f := by
    rw [chartMap_smul,chartMap_smul]
    exact he
  have eq : chartMap v (c.1,tx) = chartMap v (c.1,ty) :=
    Subtype.ext (localCubicIntegralMap_eq_of_smul v hI _ _ n hn hc f hd sm)
  have het : tx=ty := (Prod.mk.inj ((chartMap_bijective v).1 eq)).2
  exact congrArg (fun t : domain v => castVec v t.val) het

set_option maxHeartbeats 300000

theorem piece_injOn (hI : FisherCubicDiscriminantInvariant v) (n : ℕ) (hn : depth v ≤ n)
    (c : Cell v n) (f : TernaryCubic F) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    Set.InjOn (fun u : localCubicU v => u.val • f) (piece v n c) := by
  intro u hu w hw he
  obtain ⟨⟨a,x⟩,rfl⟩ := (chartMap_bijective v).2 u
  obtain ⟨⟨b,y⟩,rfl⟩ := (chartMap_bijective v).2 w
  obtain ⟨ha,hx⟩ := (piece_iff v n c a x).mp hu
  obtain ⟨hb,hy⟩ := (piece_iff v n c b y).mp hw
  subst a b
  dsimp only at he
  rw [chartMap_smul,chartMap_smul] at he
  have hx' := action_injOn v hI n hn c f hd ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩ he
  have he' : x=y := Subtype.ext ((castVec_openEmbedding v).injective hx')
  rw [he']

theorem jacobian (n : ℕ) (hn : 1 ≤ n) (c : Cell v n) (x : Axis → F)
    (hx : x ∘ Sum.inl ∈ B v n c.2) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt (scaled 1 (H v c.1).val) L x ∧
      ‖L.det‖ = ‖(36:F)‖ := by
  have hd : ‖den x‖ = 1 := B_det v n hn c.2 _ hx
  have h0 : den x ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  obtain ⟨L,hL,he⟩ := scaled_jacobian 1 one_ne_zero _ (H v c.1).det_ne_zero x h0
  exact ⟨L,hL,by rw [he,norm_mul,norm_pow,norm_inv,hd,inv_one,one_pow,mul_one]⟩

/-! The cells are cosets in U. Including the reduction modulo the maximal
ideal alongside the reduction at depth n also treats n = 0. -/

def chartClass (z : Index v × domain v) : PGL(Fin 3,O) :=
  ProjGenLinGroup.mk (chartGL v z.1 z.2)

def integralClass (u : localCubicU v) : PGL(Fin 3,O) :=
  chartClass v ((chartEquiv v).symm u)

theorem integralClass_chartMap (a : Index v) (t : domain v) :
    integralClass v (chartMap v (a,t)) = ProjGenLinGroup.mk (chartGL v a t) :=
  by
    change chartClass v ((chartEquiv v).symm (chartEquiv v (a,t))) = chartClass v (a,t)
    rw [Equiv.symm_apply_apply]

theorem integralClass_val (u : localCubicU v) :
    ProjGenLinGroup.map (O).subtype (integralClass v u) = u.val.unop := by
  obtain ⟨⟨a,t⟩,rfl⟩ := (chartMap_bijective v).2 u
  rw [integralClass_chartMap]
  rfl

theorem integralClass_mul (u w : localCubicU v) :
    integralClass v (u*w) = integralClass v w * integralClass v u := by
  apply map_injective (O).subtype Subtype.val_injective
  rw [map_mul,integralClass_val,integralClass_val,integralClass_val]
  rfl

def reduction (n : ℕ) (u : localCubicU v) :
    Index v × PGL(Fin 3,O ⧸ localResidueIdeal v n) :=
  (ProjGenLinGroup.map r (integralClass v u),
    ProjGenLinGroup.map (Ideal.Quotient.mk (localResidueIdeal v n)) (integralClass v u))

theorem reduction_mul (n : ℕ) (u w : localCubicU v) :
    reduction v n (u*w) = reduction v n w * reduction v n u := by
  rw [reduction,integralClass_mul,map_mul,map_mul]
  rfl

theorem integralGL_reduction_iff (n : ℕ) (x y : domain v) :
    let π := Ideal.Quotient.mk (localResidueIdeal v n)
    ProjGenLinGroup.mk (GeneralLinearGroup.map π (integralGL v x)) =
    ProjGenLinGroup.mk (GeneralLinearGroup.map π (integralGL v y)) ↔
      localVectorResidue v 8 n x.val = localVectorResidue v 8 n y.val := by
  intro π
  let g := GeneralLinearGroup.map π (n:=Fin 3)
  have hM (z : domain v) : (g (integralGL v z)).val = mat (π ∘ z.val) := by
    rw [←mat_map]
    rfl
  have h1 (z : domain v) : (g (integralGL v z)).val 2 2 = 1 := by
    rw [hM]
    simp [mat,tangent]
  constructor
  · intro he
    obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
    have h := congrArg (fun A : GL (Fin 3) (O ⧸ localResidueIdeal v n) => A.val 2 2) hu
    rw [scalar_entry,h1,h1,mul_one] at h
    rw [show u = 1 from Units.ext h,map_one,mul_one] at hu
    apply mat_inj
    exact (hM x).symm.trans ((congrArg Units.val hu).trans (hM y))
  · intro he
    exact congrArg ProjGenLinGroup.mk (Units.ext
      ((hM x).trans ((congrArg mat he).trans (hM y).symm)))

theorem reduction_eq_iff (n : ℕ) (u w : localCubicU v) :
    reduction v n u = reduction v n w ↔ code v n u = code v n w := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (chartMap_bijective v).2 u
  obtain ⟨⟨b,y⟩,rfl⟩ := (chartMap_bijective v).2 w
  rw [code_chartMap,code_chartMap,reduction,reduction,integralClass_chartMap,
    integralClass_chartMap,chartMap_reduction,chartMap_reduction,Prod.ext_iff,Prod.ext_iff,
    Subtype.ext_iff]
  dsimp only
  refine and_congr_right fun hab => ?_
  subst b
  rw [chartGL,chartGL,map_mul,map_mul,map_mul,map_mul,mul_left_inj,
    ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
  exact integralGL_reduction_iff v n x y

theorem code_mul_left (n : ℕ) (g u w : localCubicU v) :
    code v n (g*u) = code v n (g*w) ↔ code v n u = code v n w := by
  rw [←reduction_eq_iff,←reduction_eq_iff,reduction_mul,reduction_mul,mul_left_inj]

theorem code_mul_right (n : ℕ) (g u w : localCubicU v) :
    code v n (u*g) = code v n (w*g) ↔ code v n u = code v n w := by
  rw [←reduction_eq_iff,←reduction_eq_iff,reduction_mul,reduction_mul,mul_right_inj]

theorem code_surjective (n : ℕ) : Function.Surjective (code v n) := by
  rintro ⟨a,_,x,hx,rfl⟩
  exact ⟨_,code_chartMap v n a ⟨x,hx⟩⟩

theorem piece_translate (n : ℕ) (c d : Cell v n) :
    ∃ g : localCubicU v, (fun u => g*u) ⁻¹' piece v n d = piece v n c := by
  obtain ⟨x,rfl⟩ := code_surjective v n c
  obtain ⟨y,rfl⟩ := code_surjective v n d
  refine ⟨y*x⁻¹,?_⟩
  ext u
  have h := code_mul_left v n (y*x⁻¹) u x
  rw [inv_mul_cancel_right] at h
  exact h

theorem piece_partition (n : ℕ) :
    (⋃ c : Cell v n, piece v n c) = Set.univ ∧ Pairwise (Function.onFun Disjoint (piece v n)) := by
  constructor
  · exact Set.eq_univ_of_forall fun u => Set.mem_iUnion.mpr ⟨code v n u,rfl⟩
  · intro c d hcd
    exact Set.disjoint_left.mpr fun _ hc hd => hcd ((Eq.symm hc).trans hd)

/-- The additive coordinate volumes agree with every left-invariant
measure on U with the indicated normalization, at every positive depth. -/
theorem piece_mass [MeasurableSpace (localCubicU v)] [BorelSpace (localCubicU v)]
    (μ : Measure (localCubicU v)) [μ.IsMulLeftInvariant]
    (hm : μ univ = ENNReal.ofReal ((1-(primeNorm v)⁻¹^2)*(1-(primeNorm v)⁻¹^3)))
    (n : ℕ) (hn : 1 ≤ n) (c : Cell v n) :
    μ (piece v n c) = localFieldVectorHaar v 8 (B v n c.2) := by
  obtain ⟨hu,hp⟩ := piece_partition v n
  have he (d : Cell v n) : μ (piece v n d) = μ (piece v n c) := by
    obtain ⟨g,hg⟩ := piece_translate v n c d
    exact (measure_preimage_mul μ g _).symm.trans (congrArg μ hg)
  have hb (d : Cell v n) : localFieldVectorHaar v 8 (B v n d.2) =
      localFieldVectorHaar v 8 (B v n c.2) := by rw [B_mass,B_mass]
  let : Fintype (Cell v n) := Fintype.ofFinite _
  let : Nonempty (Cell v n) := ⟨c⟩
  rw [←hu,measure_iUnion hp (fun d => (piece_clopen v n d).isOpen.measurableSet),
    ←cell_volume v n hn] at hm
  have he' := funext he
  have hb' := funext hb
  rw [he',hb',tsum_fintype,tsum_fintype,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,
    nsmul_eq_mul,Finset.card_univ] at hm
  exact (ENNReal.mul_right_inj (by positivity) (by finiteness)).mp hm

end SelmerRank.CubicLocalCharts
