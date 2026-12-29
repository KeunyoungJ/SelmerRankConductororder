import SelmerRank.CubicWeilSlices
import SelmerRank.CubicWeilScalar
import SelmerRank.DiscreteGroupFundamentalDomain

/-! Finitely many ideal tuple classes and exact Borel representatives
for the action on regular archimedean matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
noncomputable section
open Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Set Filter Topology
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilUnfold
open scoped Classical MatrixGroups NumberField Topology nonZeroDivisors

namespace SelmerRank.HigherWeilClasses
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

def related (m : ℕ) (K : Type) [Field K] [NumberField K] : Setoid (Ideals m K) where
  r I J := ∃ g, Arrow I J g
  iseqv := ⟨fun I => ⟨1,Arrow.one I⟩,
    by rintro I J ⟨g,hg⟩; exact ⟨g⁻¹,hg.inv⟩,
    by rintro I J L ⟨g,hg⟩ ⟨h,hh⟩; exact ⟨g*h,hg.mul hh⟩⟩

def Q (m : ℕ) (K : Type) [Field K] [NumberField K] := Quotient (related m K)

def cls (I : Ideals m K) : Q m K := Quotient.mk _ I

def A (q : Q m K) : Ideals m K := Quotient.out (s:=related m K) q

theorem cls_A (q : Q m K) : cls (A q) = q := Quotient.out_eq _

theorem cover (I : Ideals m K) : ∃ (q : Q m K) (g : GL (Fin m) K), Arrow I (A q) g :=
  ⟨cls I,Quotient.exact (s:=related m K) (cls_A (cls I)).symm⟩

theorem unique {q q' : Q m K} {g : GL (Fin m) K} (h : Arrow (A q) (A q') g) : q=q' :=
  (cls_A q).symm.trans ((Quotient.sound (s:=related m K) ⟨g,h⟩).trans (cls_A q'))

theorem scale_rep (I : IdealUnit K) :
    ∃ a : Kˣ, principal a * rep (ClassGroup.mk K I) = I := by
  let J := I / rep (ClassGroup.mk K I)
  have he : ClassGroup.mk K J = 1 := by unfold J; rw [map_div,rep_class,div_self']
  obtain ⟨a,ha⟩ := (FractionalIdeal.isPrincipal_iff J.val).mp
    (ClassGroup.mk_eq_one_iff.mp he)
  have hn : a ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp (ha ▸ J.ne_zero)
  refine ⟨Units.mk0 a hn,?_⟩
  have hx : principal (Units.mk0 a hn) = J := Units.ext ha.symm
  rw [hx]
  exact div_mul_cancel _ _

theorem arrow_diag {I J : Ideals m K} (a : Fin m → Kˣ)
    (ha : ∀ i, principal (a i) * J i = I i) : Arrow I J (CubicWeilFinite.diag a) := by
  have hmaps {L M : Ideals m K} (t : Fin m → Kˣ)
      (ht : ∀ i, principal (t i) * M i = L i) : Maps L M (CubicWeilFinite.diag t) := by
    intro i j
    rw [diag_val,Matrix.diagonal_apply]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hle : (principal (t i) * M i).val ≤ (L i).val := by rw [ht i]
      rw [Units.val_mul,principal_val,FractionalIdeal.spanSingleton_mul_le_iff] at hle
      exact (mem_div _ _ _).mpr hle
    rw [ite_eq_right he]
    exact FractionalIdeal.zero_mem _
  exact ⟨hmaps a ha,hmaps (fun i => (a i)⁻¹) (fun i => by rw [map_inv,←ha i,inv_mul_cancel_left])⟩

instance finiteQ : Finite (Q m K) := by
  let f : (Fin m → Cl K) → Q m K := fun c => cls (fun i => rep (c i))
  apply Finite.of_surjective f
  intro q
  choose a ha using fun i => scale_rep (A q i)
  refine ⟨fun i => ClassGroup.mk K (A q i),?_⟩
  exact (Quotient.sound (s:=related m K) ⟨_,(arrow_diag (I:=A q) (J:=fun i => rep
    (ClassGroup.mk K (A q i))) a ha).inv⟩).trans (cls_A q)

abbrev ArchGroup (m : ℕ) (K : Type) [Field K] :=
  ∀ v : InfinitePlace K, GL (Fin m) v.Completion

theorem countableTopology : SecondCountableTopology (ArchGroup m K) := by
  let (v : InfinitePlace K) : SecondCountableTopology (GL (Fin m) v.Completion) := by
    let : SecondCountableTopology (Matrix (Fin m) (Fin m) v.Completion) := by
      change SecondCountableTopology (Fin m → Fin m → v.Completion)
      infer_instance
    let : SecondCountableTopology (Matrix (Fin m) (Fin m) v.Completion)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.secondCountableTopology
    exact Units.isEmbedding_embedProduct.secondCountableTopology
  unfold ArchGroup
  infer_instance

def rationalGL : GL (Fin m) K →* ArchGroup m K :=
  MonoidHom.pi (fun v => GeneralLinearGroup.map (algebraMap K v.Completion))

def stab (I : Ideals m K) : Subgroup (GL (Fin m) K) where
  carrier := {g | Arrow I I g}
  mul_mem' := fun h h' => Arrow.mul h h'
  one_mem' := Arrow.one I
  inv_mem' := fun h => Arrow.inv h

def arithmetic (I : Ideals m K) : Subgroup (ArchGroup m K) := (stab I).map rationalGL

def mixedEntry (g : ArchGroup m K) (i j : Fin m) : mixedSpace K :=
  InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => (g v).val i j)

omit [NumberField K] in
theorem mixedEntry_continuous (i j : Fin m) :
    Continuous (fun g : ArchGroup m K => mixedEntry g i j) := by
  have h (v : InfinitePlace K) : Continuous (fun g : ArchGroup m K => (g v).val i j) :=
    (Units.continuous_val.comp (continuous_apply v)).matrix_elem i j
  apply Continuous.prodMk
  · exact continuous_pi fun v => (Completion.isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
      (h v.val)
  · exact continuous_pi fun v => (Completion.isometry_extensionEmbedding v.val).continuous.comp (h v.val)

omit [NumberField K] in
theorem mixedEntry_rational (g : GL (Fin m) K) (i j : Fin m) :
    mixedEntry (rationalGL g) i j = mixedEmbedding K (g.val i j) := by
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rfl

theorem rational_injective : Function.Injective (rationalGL (m:=m) (K:=K)) := by
  intro g h he
  apply Units.ext
  ext i j
  apply mixedEmbedding_injective K
  rw [←mixedEntry_rational,←mixedEntry_rational,he]

def entry (I : Ideals m K) (g : arithmetic I) (i j : Fin m) : idealLattice K (I i / I j) :=
  ⟨mixedEntry g.val i j, by
    obtain ⟨u,hu,he⟩ := g.property
    rw [←he,mixedEntry_rational,mem_idealLattice]
    exact ⟨u.val i j,(show Arrow I I u from hu).1 i j,rfl⟩⟩

theorem entry_continuous (I : Ideals m K) (i j : Fin m) :
    Continuous (fun g : arithmetic I => entry I g i j) :=
  Continuous.subtype_mk ((mixedEntry_continuous i j).comp continuous_subtype_val) _

theorem arithmetic_discrete (I : Ideals m K) : DiscreteTopology (arithmetic I) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have he : ({1} : Set (arithmetic I)) =
      {g | ∀ i j, entry I g i j = entry I 1 i j} := by
    ext g
    change g = 1 ↔ _
    constructor
    · rintro rfl i j; rfl
    intro h
    obtain ⟨u,_,hu⟩ := g.property
    have h1 : u = 1 := by
      apply Units.ext
      ext i j
      have hh := congrArg Subtype.val (h i j)
      change mixedEntry g.val i j = mixedEntry 1 i j at hh
      rw [←hu,←map_one (rationalGL (m:=m) (K:=K)),mixedEntry_rational,mixedEntry_rational] at hh
      exact mixedEmbedding_injective K hh
    apply Subtype.ext
    rw [←hu,h1,map_one]
    rfl
  rw [he]
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_discrete ({entry I 1 i j} : Set (idealLattice K (I i / I j)))).preimage
      (entry_continuous I i j)

abbrev Reg (m : ℕ) (K : Type) [Field K] := {G : Arch m K | Regular G}

def groupOf (G : Reg m K) : ArchGroup m K :=
  fun v => GeneralLinearGroup.mkOfDetNeZero (Matrix.of (G.val v)) (G.property v)

omit [NumberField K] in
theorem groupOf_continuous : Continuous (groupOf (m:=m) (K:=K)) := by
  apply continuous_pi
  intro v
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun G : Reg m K => (groupOf G v).val) :=
    (continuous_apply v).comp continuous_subtype_val
  refine ⟨hc,?_⟩
  simp only [GeneralLinearGroup.coe_inv]
  rw [continuous_iff_continuousAt]
  intro G
  apply ContinuousAt.comp (g:=Inv.inv) _ hc.continuousAt
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : v.Completion → v.Completion) = Inv.inv from
    funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (G.property v)

omit [NumberField K] in
theorem groupOf_right (g : GL (Fin m) K) (G : Arch m K) (hG : Regular G) :
    groupOf (m:=m) (K:=K) ⟨right g G,regular_right g hG⟩ = groupOf ⟨G,hG⟩ * rationalGL g := by
  funext v
  apply Units.ext
  rfl

structure Selector (I : Ideals m K) where
  domain : Set (Arch m K)
  measurable : MeasurableSet domain
  regular : ∀ {G}, G ∈ domain → Regular G
  exact_right : ∀ G, Regular G →
    ∃! g : GL (Fin m) K, Arrow I I g ∧ right g G ∈ domain

theorem selector_exists (I : Ideals m K) : Nonempty (Selector I) := by
  let : SecondCountableTopology (ArchGroup m K) := countableTopology
  let : DiscreteTopology (arithmetic I) := arithmetic_discrete I
  let : MeasurableSpace (ArchGroup m K) := borel _
  let : BorelSpace (ArchGroup m K) := ⟨rfl⟩
  obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows (arithmetic I)
  let T := subgroupFundamentalSet (arithmetic I) U
  let P := (fun G : Reg m K => (groupOf G)⁻¹) ⁻¹' T
  let S := Subtype.val '' P
  have hP : MeasurableSet P :=
    (subgroupFundamentalSet_measurable (arithmetic I) U hU).preimage
      groupOf_continuous.inv.measurable
  have hS : MeasurableSet S :=
    (MeasurableEmbedding.subtype_coe regular_measurable).measurableSet_image.mpr hP
  have hreg : ∀ {G}, G ∈ S → Regular G := by
    rintro _ ⟨G,_,rfl⟩
    exact G.property
  refine ⟨⟨S,hS,hreg,?_⟩⟩
  intro G hG
  let x := groupOf (m:=m) (K:=K) ⟨G,hG⟩
  have hx (g : GL (Fin m) K) :
      right g G ∈ S ↔ rationalGL g⁻¹ * x⁻¹ ∈ T := by
    let y : Reg m K := ⟨right g G,regular_right g hG⟩
    have hy : right g G ∈ S ↔ y ∈ P := by
      constructor
      · rintro ⟨z,hz,he⟩
        exact (show z = y from Subtype.ext he) ▸ hz
      · exact fun h => ⟨y,h,rfl⟩
    rw [hy]
    change (groupOf y)⁻¹ ∈ T ↔ _
    rw [show groupOf y = x * rationalGL g from groupOf_right _ _ hG,_root_.mul_inv_rev,map_inv]
  obtain ⟨γ,hγ,huniq⟩ := subgroupFundamentalSet_existsUnique (arithmetic I) U hcov hsep x⁻¹
  obtain ⟨g,hg,eg⟩ := γ.property
  refine ⟨g⁻¹,⟨(show Arrow I I g from hg).inv,(hx _).mpr ?_⟩,?_⟩
  · rw [inv_inv,eg]
    exact hγ
  · rintro g' ⟨hg',hmem⟩
    let δ : arithmetic I := ⟨rationalGL g'⁻¹,⟨g'⁻¹,hg'.inv,rfl⟩⟩
    have he := congrArg Subtype.val (huniq δ ((hx g').mp hmem))
    have eq : rationalGL g'⁻¹ = rationalGL g := he.trans eg.symm
    exact inv_eq_iff_eq_inv.mp (rational_injective eq)

def selector (I : Ideals m K) : Selector I := (selector_exists I).some

def D (q : Q m K) : Set (Arch m K) := (selector (A q)).domain

theorem D_measurable (q : Q m K) : MeasurableSet (D q) := (selector (A q)).measurable

theorem D_regular (q : Q m K) {G : Arch m K} (h : G ∈ D q) : Regular G :=
  (selector (A q)).regular h

theorem exact_selector (I : Ideals m K) (G : Arch m K) (hG : Regular G) :
    ∃! z : Q m K × GL (Fin m) K,
      Arrow I (A z.1) z.2 ∧ right z.2 G ∈ D z.1 := by
  obtain ⟨q,g,hg⟩ := cover I
  obtain ⟨a,⟨ha,hm⟩,he⟩ := (selector (A q)).exact_right _ (regular_right g hG)
  refine ⟨(q,g*a),⟨hg.mul ha,?_⟩,?_⟩
  · rw [right_mul] at hm
    exact hm
  · rintro ⟨q',b⟩ ⟨hb,hm'⟩
    change Arrow I (A q') b at hb
    have hh := hg.inv.mul hb
    have eq : q = q' := unique hh
    subst q'
    have hba : g⁻¹*b = a := he _ ⟨hh,by rw [right_mul,mul_inv_cancel_left]; exact hm'⟩
    change (q,b) = (q,g*a)
    rw [←hba,mul_inv_cancel_left]

end SelmerRank.HigherWeilClasses
