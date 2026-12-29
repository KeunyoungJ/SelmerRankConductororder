import SelmerRank.ArchCoordinates
import SelmerRank.BarroeroWidmer
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-! A power saving for counts of ideals in ray classes, using the fundamental
cone for ordinary units and keeping all permissible residues together. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.CubicRayGeometry
variable {K : Type} [Field K] [NumberField K]

def HasGenerator (B : IntegralContent K) (T : Finset (𝓞 K ⧸ B.val)) (J I : IntegralContent K) :
    Prop := ∃ a : 𝓞 K, Ideal.span {a} = (J*I).val ∧ Ideal.Quotient.mk B.val a ∈ T

def idealCount (B : IntegralContent K) (T : Finset (𝓞 K ⧸ B.val)) (J : IntegralContent K)
    (X : ℝ) : ℕ :=
  Nat.card {I : IntegralContent K // HasGenerator B T J I ∧ (I.val.absNorm:ℝ) ≤ X}

def ptCount (J B : IntegralContent K) (r : 𝓞 K ⧸ B.val) (X : ℝ) : ℕ :=
  Nat.card {a : 𝓞 K // a ∈ J.val ∧ Ideal.Quotient.mk B.val a = r ∧
    mixedEmbedding K (a : K) ∈ fundamentalCone K ∧
    mixedEmbedding.norm (mixedEmbedding K (a : K)) ≤ X*(J.val.absNorm:ℝ)}

theorem norm_definable : RealExpScalar (mixedSpace K) mixedEmbedding.norm := by
  simp_rw [show ⇑(mixedEmbedding.norm (K:=K)) =
      fun x : mixedSpace K => ∏ v : InfinitePlace K, normAtPlace v x ^ mult v from rfl]
  exact RealExpScalar.prod Finset.univ _ (fun v _ => (normAtPlace_definable v).pow _)

theorem logMap_definable (v : {w : InfinitePlace K // w ≠ w₀}) :
    RealExpScalar (mixedSpace K) (fun p => logMap p v) :=
  (RealExpScalar.const _).mul ((normAtPlace_definable v.val).log.sub
    (norm_definable.log.mul (RealExpScalar.const _)))

theorem logMap_coord_definable (i : Fin (Units.rank K)) :
    RealExpScalar (mixedSpace K) (fun p => (unitRegionBasis K).repr (logMap p) i) := by
  let l := (unitRegionBasis K).coord i
  let b := Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀}
  have he (p : mixedSpace K) : l (logMap p) = ∑ v, logMap p v * l (b v) := by
    calc
      _ = ∑ v, l (logMap p v • b v) := by
        rw [← map_sum]
        congr 1
        exact (b.sum_repr (logMap p)).symm
      _ = _ := by simp
  change RealExpScalar _ (fun p => l (logMap p))
  simp_rw [he]
  exact RealExpScalar.sum Finset.univ _ (fun v _ => (logMap_definable v).mul (RealExpScalar.const _))

theorem cone_definable : RealExpRegion (mixedSpace K) (fun p => p ∈ fundamentalCone K) := by
  change RealExpRegion _ (fun p => logMap p ∈ ZSpan.fundamentalDomain (unitRegionBasis K) ∧
    ¬ mixedEmbedding.norm p = 0)
  simp_rw [ZSpan.mem_fundamentalDomain,Set.mem_Ico]
  exact (RealExpRegion.all _ (fun i =>
    (RealExpRegion.le (RealExpScalar.const 0) (logMap_coord_definable i)).and
    (RealExpRegion.lt (logMap_coord_definable i) (RealExpScalar.const 1)))).and
    (RealExpRegion.not (RealExpRegion.eq norm_definable (RealExpScalar.const 0)))

def coords (K : Type) [Field K] [NumberField K] :
    mixedSpace K ≃L[ℝ] (index K → ℝ) := (stdBasis K).equivFunL

theorem coords_measurePreserving : MeasurePreserving (coords K) volume volume := by
  refine ⟨(coords K).continuous.measurable,?_⟩
  have he : (stdBasis K).addHaar = (volume : Measure (mixedSpace K)) := by
    rw [Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
      ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (stdBasis K) volume),
      volume_fundamentalDomain_stdBasis]
  rw [← he,Basis.map_addHaar]
  have hb : (stdBasis K).map (coords K).toLinearEquiv = Pi.basisFun ℝ (index K) := by
    ext i j
    simp [coords,Basis.equivFunL,Pi.single_apply,eq_comm]
  rw [hb,Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
    ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (Pi.basisFun ℝ (index K)) volume),
    ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

theorem coords_le (p : mixedSpace K) (i : index K) : |coords K p i| ≤ ‖p‖ :=
  archCoordinates_left_bound (p,p) i

def lattice (A : IntegralContent K) : Submodule ℤ (index K → ℝ) :=
  ZLattice.comap ℝ (integralLattice A) (coords K).symm.toLinearMap

instance (A : IntegralContent K) : DiscreteTopology (lattice A) := by
  unfold lattice integralLattice
  infer_instance

instance (A : IntegralContent K) : IsZLattice ℝ (lattice A) := by
  unfold lattice integralLattice
  infer_instance

theorem lattice_covolume (A : IntegralContent K) :
    ZLattice.covolume (lattice A) =
      (A.val.absNorm:ℝ)*ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  have hmp : MeasurePreserving ((coords K).toHomeomorph.toMeasurableEquiv) :=
    coords_measurePreserving
  let : DiscreteTopology (integralLattice A) := by unfold integralLattice; infer_instance
  let : IsZLattice ℝ (integralLattice A) := by unfold integralLattice; infer_instance
  rw [lattice,ZLattice.covolume_comap _ _ _ hmp.symm,integralLattice_covolume]
  rfl

theorem lattice_separation (A : IntegralContent K) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ lattice A, x ≠ 0 → d ≤ euclideanCoordinateNorm x := by
  let L := lattice A
  have ho : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨d,hd,h⟩ := Metric.isOpen_singleton_iff.mp ho
  refine ⟨d,hd,?_⟩
  intro x hx hx0
  let y : L := ⟨x,hx⟩
  have hn : d ≤ ‖x‖ := by
    by_contra! hn
    apply hx0
    exact congrArg Subtype.val (h y (by simpa [dist_zero_right] using hn))
  exact hn.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).mpr
    (fun i => by simpa only [Real.norm_eq_abs,euclideanCoordinateNorm] using euclideanCoordinateNorm_ge x i))

open scoped Pointwise

def cut (K : Type) [Field K] [NumberField K] (X : ℝ) : Set (mixedSpace K) :=
  {p | p ∈ fundamentalCone K ∧ mixedEmbedding.norm p ≤ X}

theorem cut_measurable (X : ℝ) : MeasurableSet (cut K X) :=
  (measurableSet_fundamentalCone K).inter
    (measurableSet_le (mixedEmbedding.continuous_norm K).measurable measurable_const)

theorem cut_eq {X : ℝ} (hX : 0 < X) :
    cut K X = (X ^ (Module.finrank ℚ K:ℝ)⁻¹) • fundamentalCone.normLeOne K := by
  have hp : 0 < X ^ (Module.finrank ℚ K:ℝ)⁻¹ := by positivity
  have hn := (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne',fundamentalCone.mem_normLeOne,
    fundamentalCone.smul_mem_iff_mem (inv_ne_zero hp.ne'), mixedEmbedding.norm_smul,
    abs_of_pos (inv_pos.mpr hp),inv_pow,Real.rpow_inv_natCast_pow hX.le hn,
    inv_mul_le_iff₀ hX,mul_one]
  rfl

def translate (K : Type) [Field K] [NumberField K] :
    ((ℝ × mixedSpace K) × (index K → ℝ)) →ₗ[ℝ] mixedSpace K :=
  (coords K).symm.toLinearMap.comp (LinearMap.snd ℝ _ _) +
    (LinearMap.snd ℝ ℝ (mixedSpace K)).comp (LinearMap.fst ℝ _ _)

def family (z : (ℝ × mixedSpace K) × (index K → ℝ)) : Prop :=
  translate K z ∈ cut K z.1.1

theorem family_definable : RealExpRegion _ (family (K:=K)) := by
  let x := (LinearMap.fst ℝ ℝ (mixedSpace K)).comp
    (LinearMap.fst ℝ _ (index K → ℝ))
  exact (cone_definable.comp (translate K)).and
    (RealExpRegion.le (norm_definable.comp (translate K)) (RealExpScalar.linear x))

theorem family_box : ∃ R : ℝ, 0 ≤ R ∧ ∀ (X : ℝ) (t : mixedSpace K), 0 < X →
    ∀ x : index K → ℝ, family ((X,t),x) → ∀ i,
      -(coords K t i)-R*X^(Module.finrank ℚ K:ℝ)⁻¹ ≤ x i ∧
      x i ≤ -(coords K t i)+R*X^(Module.finrank ℚ K:ℝ)⁻¹ := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (fundamentalCone.isBounded_normLeOne K)
  refine ⟨max R 0, le_max_right _ _,?_⟩
  intro X t hX x hx i
  change (coords K).symm x + t ∈ cut K X at hx
  rw [cut_eq hX] at hx
  obtain ⟨p,hp,he⟩ := Set.mem_smul_set.mp hx
  have hb : |coords K ((coords K).symm x + t) i| ≤ max R 0*X^(Module.finrank ℚ K:ℝ)⁻¹ := by
    apply (coords_le _ _).trans
    rw [←he,_root_.norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hX.le _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hR p hp).trans (le_max_left _ _)) (by positivity)
  rw [map_add,(coords K).apply_symm_apply,Pi.add_apply,abs_le] at hb
  constructor <;> linarith [hb.1,hb.2]

theorem family_bounded (t : ℝ × mixedSpace K) :
    Bornology.IsBounded {x | family (t,x)} := by
  obtain ⟨X,t⟩ := t
  by_cases hX : 0 < X
  · obtain ⟨R,_,hR⟩ := family_box (K:=K)
    apply (isCompact_univ_pi (fun i : index K => isCompact_Icc
      (a := -(coords K t i)-R*X^(Module.finrank ℚ K:ℝ)⁻¹)
      (b := -(coords K t i)+R*X^(Module.finrank ℚ K:ℝ)⁻¹))).isBounded.subset
    intro x hx i _
    exact hR X t hX x hx i
  · have he : {x | family ((X,t),x)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hX ((fundamentalCone.norm_pos_of_mem hx.1).trans_le hx.2)
    rw [he]
    exact Bornology.isBounded_empty

theorem width_bound {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n) {X R d : ℝ} (hX : 1 ≤ X) (hR : 0 ≤ R) (hd : 0 < d)
    {S : Finset ι} (hS : S ≠ Finset.univ) :
    (2*R*X^(n:ℝ)⁻¹)^S.card/d^S.card ≤
      (2*R/d)^S.card*X^(1-(n:ℝ)⁻¹) := by
  have hs : S.card < n := by
    rw [←hn,←Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hS⟩)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hs)
  have hs' : (S.card:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hs
  have he : (n:ℝ)⁻¹ * (S.card:ℝ) ≤ 1-(n:ℝ)⁻¹ := by
    field_simp
    linarith
  rw [←div_pow,mul_div_right_comm,mul_pow,←Real.rpow_mul_natCast (zero_le_one.trans hX)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX he) (by positivity)



theorem projected_bound {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n)
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hsep : ∀ x ∈ L, x ≠ 0 → d ≤ euclideanCoordinateNorm x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (t : ι → ℝ) (U : Set (ι → ℝ)), 1 ≤ X →
      (∀ x ∈ U, ∀ i, -t i - R*X^(n:ℝ)⁻¹ ≤ x i ∧ x i ≤ -t i + R*X^(n:ℝ)⁻¹) →
      projectedLatticeError L U ≤ C*X^(1-(n:ℝ)⁻¹) := by
  let S := (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ)
  refine ⟨∑ U ∈ S, (2*R/d)^U.card, Finset.sum_nonneg fun _ _ => by positivity,?_⟩
  intro X t U hX hbox
  let l : ι → ℝ := fun i => -t i-R*X^(n:ℝ)⁻¹
  let u : ι → ℝ := fun i => -t i+R*X^(n:ℝ)⁻¹
  have hu : ∀ i, l i ≤ u i := by
    intro i
    have hnn : 0 ≤ R*X^(n:ℝ)⁻¹ := by positivity
    exact (sub_le_self _ hnn).trans (le_add_of_nonneg_right hnn)
  apply (projectedLatticeError_le_box L U l u hbox hu hd hsep).trans
  have hwidth (i) : u i-l i = 2*R*X^(n:ℝ)⁻¹ := by dsimp [l,u]; ring
  simp_rw [hwidth, Finset.prod_const, Finset.sum_mul]
  exact Finset.sum_le_sum fun V hV => width_bound hn hX hR hd (Finset.mem_filter.mp hV).2

/-- The constant is independent of the translation. -/
theorem discrepancy (hBW : BarroeroWidmerInput) (A : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (t : mixedSpace K), 1 ≤ X →
      latticeDiscrepancy (lattice A) {x | family ((X,t),x)} ≤
        C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  let : Nonempty (index K) := Fintype.card_pos_iff.mp
    (by rw [archCoordinates_index_card]; exact Module.finrank_pos)
  obtain ⟨B,hB,h⟩ := hBW (index K) (ℝ × mixedSpace K) (family (K:=K)) (family_definable (K:=K)) (family_bounded (K:=K))
  obtain ⟨R,hR,hbox⟩ := family_box (K:=K)
  obtain ⟨d,hd,hsep⟩ := lattice_separation A
  obtain ⟨C,hC,hp⟩ := projected_bound archCoordinates_index_card (lattice A) hR hd hsep
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro X t hX
  apply (h (X,t) (lattice A)).trans
  rw [mul_assoc B]
  exact mul_le_mul_of_nonneg_left
    (hp X (coords K t) _ hX (hbox X t (zero_lt_one.trans_le hX))) hB

theorem family_volume {X : ℝ} (hX : 0 < X) (t : mixedSpace K) :
    volume.real {x | family ((X,t),x)} = X*volume.real (fundamentalCone.normLeOne K) := by
  have hmp : MeasurePreserving ((coords K).toHomeomorph.toMeasurableEquiv) :=
    coords_measurePreserving
  change volume.real ((coords K).symm ⁻¹' ((fun p : mixedSpace K => p+t) ⁻¹' cut K X)) = _
  have ht : MeasurableSet ((fun p : mixedSpace K => p+t) ⁻¹' cut K X) :=
    (cut_measurable X).preimage (continuous_id.add continuous_const).measurable
  have he := hmp.symm.measureReal_preimage ht.nullMeasurableSet
  change volume.real ((coords K).symm ⁻¹' ((fun p : mixedSpace K => p+t) ⁻¹' cut K X)) = _ at he
  rw [he, Measure.real_def, measure_preimage_add_right, cut_eq hX,
    Measure.addHaar_smul_of_nonneg _ (Real.rpow_nonneg hX.le _), mixedEmbedding.finrank,
    Real.rpow_inv_natCast_pow hX.le Module.finrank_pos.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hX.le]
  rfl

/-- A single congruence is a translate of the product ideal. -/
theorem exists_lift {J B : IntegralContent K} (h : IsCoprime J.val B.val) (r : 𝓞 K ⧸ B.val) :
    ∃ y : 𝓞 K, y ∈ J.val ∧ Ideal.Quotient.mk B.val y = r := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  have ha : a ∈ J.val ⊔ B.val := by rw [Ideal.isCoprime_iff_sup_eq.mp h]; exact Submodule.mem_top
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ha
  exact ⟨y,hy,by rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hz,add_zero]⟩

def embed : 𝓞 K →+ mixedSpace K :=
  ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom

theorem embed_injective : Function.Injective (embed (K:=K)) := by
  intro a b h
  exact Subtype.ext ((mixedEmbedding K).injective h)

theorem lattice_mem_iff (A : IntegralContent K) (a : 𝓞 K) :
    coords K (embed a) ∈ lattice A ↔ a ∈ A.val := by
  change (coords K).symm (coords K (embed a)) ∈ integralLattice A ↔ _
  rw [(coords K).symm_apply_apply, integralLattice_mem]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨b,hb,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    exact embed_injective (a₁:=b) (a₂:=a) he ▸ hb
  · exact fun ha => ⟨(a:K),(FractionalIdeal.mem_coeIdeal _).mpr ⟨a,ha,rfl⟩,rfl⟩

theorem lattice_exists (A : IntegralContent K) {x : index K → ℝ} (hx : x ∈ lattice A) :
    ∃ a : 𝓞 K, a ∈ A.val ∧ coords K (embed a) = x := by
  change (coords K).symm x ∈ integralLattice A at hx
  obtain ⟨z,hz,he⟩ := (integralLattice_mem _ _).mp hx
  obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
  exact ⟨a,ha,(coords K).eq_symm_apply.mp he⟩

theorem pt_bijOn {J B : IntegralContent K} (h : IsCoprime J.val B.val)
    {y : 𝓞 K} (hy : y ∈ J.val) (X : ℝ) :
    Set.BijOn (fun a : 𝓞 K => coords K (embed (a-y)))
      {a : 𝓞 K | a ∈ J.val ∧ Ideal.Quotient.mk B.val a = Ideal.Quotient.mk B.val y ∧
        embed a ∈ cut K (X*J.val.absNorm)}
      {x | x ∈ lattice (J*B) ∧ family ((X*J.val.absNorm,embed y),x)} := by
  constructor
  · intro a ha
    refine ⟨(lattice_mem_iff _ _).mpr ?_,?_⟩
    · rw [Submonoid.coe_mul,Ideal.mul_eq_inf_of_isCoprime h]
      exact ⟨J.val.sub_mem ha.1 hy,Ideal.Quotient.eq.mp ha.2.1⟩
    · change (coords K).symm (coords K (embed (a-y))) + embed y ∈ _
      rw [(coords K).symm_apply_apply,map_sub,sub_add_cancel]
      exact ha.2.2
  constructor
  · exact (fun a _ b _ he => sub_left_inj.mp
      (embed_injective ((coords K).injective he)))
  · rintro x ⟨hx,hf⟩
    obtain ⟨a,ha,rfl⟩ := lattice_exists _ hx
    rw [Submonoid.coe_mul,Ideal.mul_eq_inf_of_isCoprime h,Ideal.mem_inf] at ha
    change (coords K).symm (coords K (embed a)) + embed y ∈ _ at hf
    rw [(coords K).symm_apply_apply] at hf
    refine ⟨a+y,⟨J.val.add_mem ha.1 hy,?_,?_⟩,?_⟩
    · rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha.2,zero_add]
    · rw [map_add]
      exact hf
    · simp only [add_sub_cancel_right]

theorem ptCount_eq {J B : IntegralContent K} (h : IsCoprime J.val B.val)
    {y : 𝓞 K} (hy : y ∈ J.val) (X : ℝ) :
    ptCount J B (Ideal.Quotient.mk B.val y) X =
      Nat.card {x // x ∈ lattice (J*B) ∧ family ((X*J.val.absNorm,embed y),x)} :=
  Nat.card_congr (Set.BijOn.equiv _ (pt_bijOn h hy X))

theorem pt_finite {J B : IntegralContent K} (h : IsCoprime J.val B.val)
    (r : 𝓞 K ⧸ B.val) (X : ℝ) :
    {a : 𝓞 K | a ∈ J.val ∧ Ideal.Quotient.mk B.val a = r ∧
      embed a ∈ cut K (X*J.val.absNorm)}.Finite := by
  obtain ⟨y,hy,rfl⟩ := exists_lift h r
  apply (pt_bijOn h hy X).finite_iff_finite.mpr
  let L := lattice (J*B)
  let : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  have hf : ({x | family ((X*J.val.absNorm,embed y),x)} ∩ (L.toAddSubgroup : Set _)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (family_bounded (X*J.val.absNorm,embed y)) AddSubgroup.isClosed_of_discreteTopology
  exact hf.subset fun x hx => ⟨hx.2,hx.1⟩

theorem ptCount_asymptotic (hBW : BarroeroWidmerInput) (B : IntegralContent K) :
    ∃ b : ℝ, ∀ J : IntegralContent K, IsCoprime J.val B.val →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ r : 𝓞 K ⧸ B.val,
      |(ptCount J B r X:ℝ)-b*X| ≤ C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  refine ⟨volume.real (fundamentalCone.normLeOne K)/
    (B.val.absNorm*ZLattice.covolume (mixedEmbedding.integerLattice K)),?_⟩
  intro J h
  obtain ⟨C,hC,hd⟩ := discrepancy hBW (J*B)
  have hJ : 1 ≤ (J.val.absNorm:ℝ) := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hJ' := zero_lt_one.trans_le hJ
  refine ⟨C*(J.val.absNorm:ℝ)^(1-(Module.finrank ℚ K:ℝ)⁻¹),by positivity,?_⟩
  intro X hX r
  obtain ⟨y,hy,rfl⟩ := exists_lift h r
  have hx : 1 ≤ X*J.val.absNorm := one_le_mul_of_one_le_of_one_le hX hJ
  have hx' := zero_lt_one.trans_le hx
  have ht := hd (X*J.val.absNorm) (embed y) hx
  rw [latticeDiscrepancy,family_volume hx',lattice_covolume,Submonoid.coe_mul,map_mul,Nat.cast_mul,
    Real.mul_rpow (zero_le_one.trans hX) hJ'.le,mul_comm (X^(_ : ℝ)),←mul_assoc] at ht
  rw [ptCount_eq h hy]
  convert ht using 3
  field_simp

def allPoints (B : IntegralContent K) (T : Finset (𝓞 K ⧸ B.val)) (J : IntegralContent K)
    (X : ℝ) : Set (𝓞 K) :=
  {a | a ∈ J.val ∧ Ideal.Quotient.mk B.val a ∈ T ∧ embed a ∈ cut K (X*J.val.absNorm)}

theorem allPoints_count {J B : IntegralContent K} (h : IsCoprime J.val B.val)
    (T : Finset (𝓞 K ⧸ B.val)) (X : ℝ) :
    Nat.card (allPoints B T J X) = ∑ r ∈ T, ptCount J B r X := by
  let A := {a : 𝓞 K | a ∈ J.val ∧ embed a ∈ cut K (X*J.val.absNorm)}
  let q := fun a : A => Ideal.Quotient.mk B.val a.val
  have hf (r) : {a | q a = r}.Finite := by
    apply Set.Finite.of_finite_image (f := fun a : A => a.val) _ Subtype.val_injective.injOn
    apply (pt_finite h r X).subset
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a.property.1,ha,a.property.2⟩
  have he (r) : Nat.card {a // q a = r} = ptCount J B r X := by
    apply Nat.card_congr
    exact {
      toFun := fun a => ⟨a.val.val,a.val.property.1,a.property,a.val.property.2⟩
      invFun := fun a => ⟨⟨a.val,a.property.1,a.property.2.2⟩,a.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

  rw [← Finset.sum_congr rfl (fun r _ => he r),
    ← Finset.card_preimage_eq_sum_card_image_eq (f:=q) (fun r _ => hf r)]
  apply Nat.card_congr
  exact {
    toFun := fun a => ⟨⟨a.val,a.property.1,a.property.2.2⟩,a.property.2.1⟩
    invFun := fun a => ⟨a.val.val,a.val.property.1,a.property,a.val.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem allPoints_asymptotic (hBW : BarroeroWidmerInput) (B : IntegralContent K)
    (T : Finset (𝓞 K ⧸ B.val)) :
    ∃ b : ℝ, ∀ J : IntegralContent K, IsCoprime J.val B.val →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |(Nat.card (allPoints B T J X):ℝ)-b*X| ≤ C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  obtain ⟨b,hb⟩ := ptCount_asymptotic hBW B
  refine ⟨(T.card:ℝ)*b,?_⟩
  intro J h
  obtain ⟨C,hC,hp⟩ := hb J h
  refine ⟨(T.card:ℝ)*C,by positivity,?_⟩
  intro X hX
  rw [allPoints_count h, Nat.cast_sum, mul_assoc, mul_assoc (T.card:ℝ) C,
    ←nsmul_eq_mul,←Finset.sum_const, ←Finset.sum_sub_distrib,←nsmul_eq_mul,←Finset.sum_const]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hp X hX r)

/-- Mixed norm and ideal norm use the same normalization. -/
theorem norm_embed (a : 𝓞 K) :
    mixedEmbedding.norm (embed a) = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  change mixedEmbedding.norm (mixedEmbedding K (a:K)) = _
  rw [Ideal.absNorm_span_singleton,Nat.cast_natAbs,← Rat.cast_intCast,Int.cast_abs,
    Algebra.coe_norm_int,mixedEmbedding.norm_eq_norm]

theorem span_norm {a : 𝓞 K} {J I : IntegralContent K} (h : Ideal.span {a} = (J*I).val) :
    mixedEmbedding.norm (embed a) = (I.val.absNorm:ℝ)*J.val.absNorm := by
  rw [norm_embed,h,Submonoid.coe_mul,map_mul,Nat.cast_mul,mul_comm]

theorem embed_unit_mul (u : (𝓞 K)ˣ) (a : 𝓞 K) :
    embed (u.val*a) = u • embed a :=
  (mixedEmbedding.unit_smul_eq_iff_mul_eq.mpr rfl).symm

def admissible (B : IntegralContent K) (T : Finset (𝓞 K ⧸ B.val)) (J : IntegralContent K)
    (X : ℝ) : Set (IntegralContent K) :=
  {I | HasGenerator B T J I ∧ (I.val.absNorm:ℝ) ≤ X}

section UnitAction
variable {B J : IntegralContent K} {T : Finset (𝓞 K ⧸ B.val)} {X : ℝ}

theorem allPoints_ne_zero {a : 𝓞 K} (ha : a ∈ allPoints B T J X) : a ≠ 0 := by
  intro he
  have h := fundamentalCone.norm_pos_of_mem ha.2.2.1
  rw [he,map_zero,map_zero] at h
  exact h.false

theorem allPoints_has_ideal (a : allPoints B T J X) :
    ∃ I : admissible B T J X, Ideal.span {a.val} = (J*I.val).val := by
  obtain ⟨I,hI⟩ := Ideal.dvd_span_singleton.mpr a.property.1
  have hn : I ≠ 0 := by
    intro he
    rw [he,mul_zero] at hI
    exact allPoints_ne_zero a.property (Ideal.span_singleton_eq_bot.mp hI)
  let i : IntegralContent K := ⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩
  have hs : Ideal.span {a.val} = (J*i).val := hI
  refine ⟨⟨i,⟨a.val,hs,a.property.2.1⟩,?_⟩,hs⟩
  have hp : 0 < (J.val.absNorm:ℝ) := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [←span_norm hs]
  exact a.property.2.2.2

variable (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, Ideal.Quotient.mk B.val a ∈ T →
  Ideal.Quotient.mk B.val (u.val*a) ∈ T)
include hT

theorem admissible_has_point (I : admissible B T J X) :
    ∃ a : allPoints B T J X, Ideal.span {a.val} = (J*I.val).val := by
  obtain ⟨a,ha,hat⟩ := I.property.1
  have hp : mixedEmbedding.norm (embed a) ≠ 0 := by
    rw [norm_embed,ha]
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors _)
  obtain ⟨u,hu⟩ := fundamentalCone.exists_unit_smul_mem hp
  have hs : Ideal.span {u.val*a} = (J*I.val).val :=
    (Ideal.span_singleton_mul_left_unit u.isUnit a).trans ha
  refine ⟨⟨u.val*a,Ideal.dvd_span_singleton.mp ?_,hT u a hat,?_,?_⟩,hs⟩
  · rw [hs]
    exact dvd_mul_right _ _
  · rw [embed_unit_mul]
    exact hu
  · rw [span_norm hs]
    exact mul_le_mul_of_nonneg_right I.property.2 (Nat.cast_nonneg _)

theorem torsion_action (u : Units.torsion K) (a : allPoints B T J X) :
    u.val.val*a.val ∈ allPoints B T J X := by
  refine ⟨J.val.mul_mem_left _ a.property.1,hT u.val _ a.property.2.1,?_,?_⟩
  · rw [embed_unit_mul]
    exact (fundamentalCone.unit_smul_mem_iff_mem_torsion a.property.2.2.1 _).mpr u.property
  · rw [embed_unit_mul,mixedEmbedding.norm_unit_smul]
    exact a.property.2.2.2

omit hT in
theorem same_span_iff (a b : allPoints B T J X) :
    Ideal.span {a.val} = Ideal.span {b.val} ↔
      ∃ u : Units.torsion K, u.val.val*a.val = b.val := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
    have hu' : u.val*a.val = b.val := (mul_comm _ _).trans hu
    refine ⟨⟨u,?_⟩,hu'⟩
    rw [← fundamentalCone.unit_smul_mem_iff_mem_torsion a.property.2.2.1,←embed_unit_mul,hu']
    exact b.property.2.2.1
  · rintro ⟨u,hu⟩
    rw [←hu,Ideal.span_singleton_mul_left_unit u.val.isUnit]

end UnitAction

/-- Each admissible ideal contributes exactly one point for each root of unity. -/
theorem idealCount_mul_torsion (B : IntegralContent K) (T : Finset (𝓞 K ⧸ B.val))
    (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, Ideal.Quotient.mk B.val a ∈ T →
      Ideal.Quotient.mk B.val (u.val*a) ∈ T)
    (J : IntegralContent K) (X : ℝ) :
    idealCount B T J X * Units.torsionOrder K = Nat.card (allPoints B T J X) := by
  choose f hf using fun I : admissible B T J X => admissible_has_point hT I
  let F : admissible B T J X × Units.torsion K → allPoints B T J X :=
    fun z => ⟨z.2.val.val*(f z.1).val,torsion_action hT z.2 (f z.1)⟩
  have hi : Function.Injective F := by
    rintro ⟨I,u⟩ ⟨I',v⟩ he
    have h' : u.val.val*(f I).val = v.val.val*(f I').val := congrArg Subtype.val he
    have hs := congrArg (fun a : 𝓞 K => Ideal.span {a}) h'
    rw [Ideal.span_singleton_mul_left_unit u.val.isUnit,
      Ideal.span_singleton_mul_left_unit v.val.isUnit,hf,hf] at hs
    have heI : I = I' := Subtype.ext (mul_left_cancel (show J*I.val = J*I'.val from Subtype.ext hs))
    subst I'
    exact Prod.ext rfl (Subtype.ext (Units.ext (mul_right_cancel₀
      (allPoints_ne_zero (f I).property) h')))
  have hs : Function.Surjective F := by
    intro a
    obtain ⟨I,hI⟩ := allPoints_has_ideal a
    obtain ⟨u,hu⟩ := (same_span_iff (f I) a).mp ((hf I).trans hI.symm)
    exact ⟨(I,u),Subtype.ext hu⟩
  exact (Nat.card_prod _ _).symm.trans (Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩))

/-- Uniform leading term for all inverse ideal representatives prime to the modulus.
The implicit constant may depend on the chosen representative. -/
theorem idealCount_asymptotic (hBW : BarroeroWidmerInput) (B : IntegralContent K)
    (T : Finset (𝓞 K ⧸ B.val))
    (hT : ∀ u : (𝓞 K)ˣ, ∀ a : 𝓞 K, Ideal.Quotient.mk B.val a ∈ T →
      Ideal.Quotient.mk B.val (u.val*a) ∈ T) :
    ∃ b : ℝ, ∀ J : IntegralContent K, IsCoprime J.val B.val →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |(idealCount B T J X:ℝ)-b*X| ≤ C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  obtain ⟨b,hb⟩ := allPoints_asymptotic hBW B T
  let t : ℝ := Units.torsionOrder K
  have ht : 0 < t := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  refine ⟨b/t,?_⟩
  intro J h
  obtain ⟨C,hC,hp⟩ := hb J h
  refine ⟨C/t,div_nonneg hC ht.le,?_⟩
  intro X hX
  have h' := hp X hX
  rw [←idealCount_mul_torsion B T hT J X,Nat.cast_mul] at h'
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ht,←abs_of_pos ht,←abs_mul,
    abs_of_pos ht,sub_mul,div_mul_cancel₀ _ ht.ne']
  exact h'

end SelmerRank.CubicRayGeometry
