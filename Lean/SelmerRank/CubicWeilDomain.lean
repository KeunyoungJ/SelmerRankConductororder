import SelmerRank.CubicArchHaar

/-!
A measurable set of representatives of PGL₃ over the adeles modulo
the rational diagonal, for the normalization used in ar194.
The class decomposition and its mass are independent of any evaluation
of the Tamagawa number.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Topology

namespace SelmerRank.CubicPoint
open CubicArchHaar CubicFiniteProduct CubicSiegel CubicLocalCalibration
variable {K : Type} [Field K] [NumberField K]

abbrev CubicWeilGroup (K : Type) [Field K] [NumberField K] :=
  CubicFiniteAdeles K × CubicArchGroup K

def cubicWeilDiagonal : (PGL(Fin 3,K))ᵐᵒᵖ →* CubicWeilGroup K :=
  cubicAdelicDiagonal.prod cubicRationalArchMap

/-- The groups are opposites. Left translation by the rational diagonal
therefore realizes the right quotient G(A)/G(K) used by Weil. -/
def cubicWeilRepresentativeSet (D : Set (CubicWeilGroup K)) : Prop :=
  ∀ z : CubicWeilGroup K, ∃! g : (PGL(Fin 3,K))ᵐᵒᵖ, cubicWeilDiagonal g * z ∈ D

def cubicWeilFiniteSlice (q : CubicAdelicClass K) : Set (CubicFiniteAdeles K) :=
  (fun y => cubicAdelicNormalizedBeta q * y) ⁻¹' (cubicAdelicU (K:=K) : Set (CubicFiniteAdeles K))

theorem cubicWeilFiniteSlice_cover (y : CubicFiniteAdeles K) :
    ∃ q : CubicAdelicClass K, ∃ g : (PGL(Fin 3,K))ᵐᵒᵖ,
      cubicAdelicDiagonal g * y ∈ cubicWeilFiniteSlice q := by
  obtain ⟨q,u,g,hg⟩ := cubicAdelicNormalizedBeta_cover y⁻¹
  refine ⟨q,g,?_⟩
  change cubicAdelicNormalizedBeta q * (cubicAdelicDiagonal g * y) ∈ cubicAdelicU
  rw [show cubicAdelicNormalizedBeta q * (cubicAdelicDiagonal g * y) = u.val⁻¹ by
    calc
      _ = u.val⁻¹ * (u.val * cubicAdelicNormalizedBeta q * cubicAdelicDiagonal g) * y := by group
      _ = _ := by rw [←hg]; group]
  exact cubicAdelicU.inv_mem u.property

theorem cubicWeilFiniteSlice_unique (y : CubicFiniteAdeles K)
    {q r : CubicAdelicClass K} {g h : (PGL(Fin 3,K))ᵐᵒᵖ}
    (hg : cubicAdelicDiagonal g * y ∈ cubicWeilFiniteSlice q)
    (hh : cubicAdelicDiagonal h * y ∈ cubicWeilFiniteSlice r) :
    q = r ∧ h*g⁻¹ ∈ cubicBetaGroup (cubicAdelicNormalizedBeta q) := by
  let a := cubicAdelicNormalizedBeta q
  let b := cubicAdelicNormalizedBeta r
  let φ := cubicAdelicDiagonal (K:=K)
  have hu : b*φ h* (φ g)⁻¹*a⁻¹ ∈ cubicAdelicU := by
    rw [show b*φ h*(φ g)⁻¹*a⁻¹ = (b*(φ h*y))*(a*(φ g*y))⁻¹ by group]
    exact cubicAdelicU.mul_mem hh (cubicAdelicU.inv_mem hg)
  have hqr : q = r := by
    refine cubicAdelicNormalizedBeta_unique q r ⟨⟨_,hu⟩,g*h⁻¹,?_⟩
    change b = b*φ h*(φ g)⁻¹*a⁻¹*a*φ (g*h⁻¹)
    rw [map_mul,map_inv]
    group
  refine ⟨hqr,?_⟩
  change a*φ (h*g⁻¹)*a⁻¹ ∈ cubicAdelicU
  rw [map_mul,map_inv,←mul_assoc]
  rwa [show b=a by rw [show b=cubicAdelicNormalizedBeta r from rfl,←hqr]] at hu

theorem cubicWeilFiniteSlice_mul {q : CubicAdelicClass K} {y : CubicFiniteAdeles K}
    (hy : y ∈ cubicWeilFiniteSlice q) {g : (PGL(Fin 3,K))ᵐᵒᵖ}
    (hg : g ∈ cubicBetaGroup (cubicAdelicNormalizedBeta q)) :
    cubicAdelicDiagonal g * y ∈ cubicWeilFiniteSlice q := by
  let a := cubicAdelicNormalizedBeta q
  change a*(cubicAdelicDiagonal g*y) ∈ cubicAdelicU
  rw [show a*(cubicAdelicDiagonal g*y) = (a*cubicAdelicDiagonal g*a⁻¹)*(a*y) by group]
  exact cubicAdelicU.mul_mem hg hy

def cubicWeilDomain (F : CubicAdelicClass K → Set (CubicArchGroup K)) :
    Set (CubicWeilGroup K) := ⋃ q, cubicWeilFiniteSlice q ×ˢ F q

theorem cubicWeilDomain_exact (F : CubicAdelicClass K → Set (CubicArchGroup K))
    (hF : ∀ q x, ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta q), t.val * x ∈ F q) :
    cubicWeilRepresentativeSet (cubicWeilDomain F) := by
  rintro ⟨y,x⟩
  obtain ⟨q,g,hg⟩ := cubicWeilFiniteSlice_cover y
  obtain ⟨t,ht,huniq⟩ := hF q (cubicRationalArchMap g*x)
  obtain ⟨a,ha,he⟩ := t.property
  refine ⟨a*g,mem_iUnion.mpr ⟨q,?_⟩,?_⟩
  · change cubicAdelicDiagonal (a*g)*y ∈ cubicWeilFiniteSlice q ∧
      cubicRationalArchMap (a*g)*x ∈ F q
    rw [map_mul,map_mul,mul_assoc,mul_assoc,he]
    exact ⟨cubicWeilFiniteSlice_mul hg ha,ht⟩
  · intro b hb
    obtain ⟨r,hr⟩ := mem_iUnion.mp hb
    change cubicAdelicDiagonal b*y ∈ cubicWeilFiniteSlice r ∧
      cubicRationalArchMap b*x ∈ F r at hr
    obtain ⟨hqr,hb'⟩ := cubicWeilFiniteSlice_unique y hg hr.1
    subst r
    let u : cubicBetaArchGroup (cubicAdelicNormalizedBeta q) := ⟨cubicRationalArchMap (b*g⁻¹),_,hb',rfl⟩
    have hu : u.val*(cubicRationalArchMap g*x) ∈ F q := by
      rw [show u.val=cubicRationalArchMap (b*g⁻¹) from rfl,map_mul,map_inv]
      simpa only [mul_assoc,inv_mul_cancel_left] using hr.2
    have hu' : b*g⁻¹ = a := cubicRationalArchMap_injective
      ((congrArg Subtype.val (huniq u hu)).trans he.symm)
    rw [←hu',inv_mul_cancel_right]

instance cubicFiniteAdeles_measurableSpace : MeasurableSpace (CubicFiniteAdeles K) := borel _
instance cubicFiniteAdeles_borelSpace : BorelSpace (CubicFiniteAdeles K) := ⟨rfl⟩

def cubicWeilFiniteCompact (K : Type) [Field K] [NumberField K] :
    TopologicalSpace.PositiveCompacts (CubicFiniteAdeles K) :=
  ⟨⟨(cubicAdelicU (K:=K) : Set (CubicFiniteAdeles K)),cubicAdelicU_isCompact⟩,
    by rw [cubicAdelicU_isOpen.interior_eq]; exact ⟨1,cubicAdelicU.one_mem⟩⟩

def cubicWeilFiniteHaar (K : Type) [Field K] [NumberField K] : Measure (CubicFiniteAdeles K) :=
  Measure.haarMeasure (cubicWeilFiniteCompact K)

instance cubicWeilFiniteHaar_isHaar : (cubicWeilFiniteHaar K).IsHaarMeasure := by
  unfold cubicWeilFiniteHaar
  infer_instance

theorem cubicWeilFiniteHaar_self :
    cubicWeilFiniteHaar K (cubicAdelicU (K:=K) : Set (CubicFiniteAdeles K)) = 1 :=
  Measure.haarMeasure_self (K₀:=cubicWeilFiniteCompact K)

theorem cubicWeilFiniteSlice_volume (q : CubicAdelicClass K) :
    cubicWeilFiniteHaar K (cubicWeilFiniteSlice q) = 1 := by
  rw [cubicWeilFiniteSlice,measure_preimage_mul,cubicWeilFiniteHaar_self]

theorem cubicWeilFiniteSlice_measurable (q : CubicAdelicClass K) :
    MeasurableSet (cubicWeilFiniteSlice q) :=
  (cubicAdelicU_isOpen.preimage (continuous_const.mul continuous_id)).measurableSet

instance cubicWeilGauge_sFinite : SFinite (weilGauge K) := by
  obtain ⟨C,_,_,h⟩ := mixedMeasure_scale K
  rw [weilGauge_eq,h]
  infer_instance

/-- The finite Haar measure gives the integral subgroup volume one.
The archimedean gauge uses twice plane area at a complex place. -/
def cubicWeilBaseMeasure (K : Type) [Field K] [NumberField K] : Measure (CubicWeilGroup K) :=
  (cubicWeilFiniteHaar K).prod (weilGauge K)

variable (F : CubicAdelicClass K → Set (CubicArchGroup K))

theorem cubicWeilDomain_measurable (hF : ∀ q, MeasurableSet (F q)) :
    MeasurableSet (cubicWeilDomain F) := by
  let := cubicAdelicClass_finite (K:=K)
  exact MeasurableSet.iUnion fun q => (cubicWeilFiniteSlice_measurable q).prod (hF q)

theorem cubicWeilDomain_measure (hF : ∀ q, MeasurableSet (F q)) :
    cubicWeilBaseMeasure K (cubicWeilDomain F) =
      ∑' q, weilGauge K (F q) := by
  let := cubicAdelicClass_finite (K:=K)
  have hd : Pairwise (Function.onFun Disjoint (fun q => cubicWeilFiniteSlice q ×ˢ F q)) := by
    intro q r hqr
    apply Set.disjoint_left.mpr
    intro z hz hw
    have hq : cubicAdelicDiagonal 1 * z.1 ∈ cubicWeilFiniteSlice q := by
      rw [map_one,one_mul]; exact hz.1
    have hr : cubicAdelicDiagonal 1 * z.1 ∈ cubicWeilFiniteSlice r := by
      rw [map_one,one_mul]; exact hw.1
    exact hqr (cubicWeilFiniteSlice_unique z.1 hq hr).1
  rw [cubicWeilDomain,measure_iUnion hd
    (fun q => (cubicWeilFiniteSlice_measurable q).prod (hF q))]
  apply tsum_congr
  intro q
  rw [cubicWeilBaseMeasure,Measure.prod_prod,cubicWeilFiniteSlice_volume,one_mul]

instance cubicWeilGauge_invariant : (weilGauge K).IsMulLeftInvariant := by
  obtain ⟨C,_,_,h⟩ := mixedMeasure_scale K
  rw [weilGauge_eq,h]
  infer_instance

/-- Discreteness suffices for the exact class decomposition, including
the case of infinite covolume. No Siegel cover enters this formula. -/
theorem cubicWeilDomain_exists (K : Type) [Field K] [NumberField K] :
    ∃ D : Set (CubicWeilGroup K), MeasurableSet D ∧ cubicWeilRepresentativeSet D ∧
      cubicWeilBaseMeasure K D =
        ∑' q : CubicAdelicClass K,
          MeasureTheory.covolume (cubicBetaArchGroup (cubicAdelicNormalizedBeta q))
            (CubicArchGroup K) (weilGauge K) := by
  have h (q : CubicAdelicClass K) : ∃ E : Set (CubicArchGroup K), MeasurableSet E ∧
      ∀ x, ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta q), t.val*x ∈ E := by
    let Γ := cubicBetaArchGroup (cubicAdelicNormalizedBeta q)
    let : DiscreteTopology Γ := cubicBetaArchGroup_discrete _
    let : Countable Γ := cubicBetaArchGroup_countable _
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows Γ
    exact ⟨_,subgroupFundamentalSet_measurable Γ U hU,
      subgroupFundamentalSet_existsUnique Γ U hcov hsep⟩
  choose E hm hu using h
  refine ⟨cubicWeilDomain E,cubicWeilDomain_measurable E hm,
    cubicWeilDomain_exact E hu,(cubicWeilDomain_measure E hm).trans ?_⟩
  apply tsum_congr
  intro q
  let := cubicBetaArchGroup_countable (cubicAdelicNormalizedBeta q)
  have hfd : IsFundamentalDomain (cubicBetaArchGroup (cubicAdelicNormalizedBeta q))
      (E q) (weilGauge K) := IsFundamentalDomain.mk' (hm q).nullMeasurableSet (hu q)
  exact (hfd.covolume_eq_volume _).symm

theorem cubicWeilDomain_of_fundamental
    (hF : ∀ q, IsFundamentalDomain (cubicBetaArchGroup (cubicAdelicNormalizedBeta q))
      (F q) (cubicArchHaarMeasure K)) :
    ∃ D : Set (CubicWeilGroup K), MeasurableSet D ∧ cubicWeilRepresentativeSet D ∧
      cubicWeilBaseMeasure K D = ∑' q, weilGauge K (F q) := by
  obtain ⟨D,hm,hd,hD⟩ := cubicWeilDomain_exists K
  refine ⟨D,hm,hd,hD.trans ?_⟩
  apply tsum_congr
  intro q
  let := cubicBetaArchGroup_countable (cubicAdelicNormalizedBeta q)
  have hμ : weilGauge K ≪ cubicArchHaarMeasure K := by
    obtain ⟨C,_,_,hC⟩ := mixedMeasure_scale K
    rw [weilGauge_eq,hC]
    exact Measure.smul_absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  exact ((hF q).mono hμ).covolume_eq_volume _

section
local instance localMeasurable (v : FinitePrime K) : MeasurableSpace (LocalCubicPGL v) := borel _
local instance localBorel (v : FinitePrime K) : BorelSpace (LocalCubicPGL v) := ⟨rfl⟩

/-- The finite correction uses the local projective Haar measures appearing
in the ten-coordinate change of variables. -/
def cubicWeilLocalMass (v : FinitePrime K) : ℝ :=
  (groupHaar v).real (localCubicU v : Set (LocalCubicPGL v))

theorem cubicWeilLocalMass_eq (v : FinitePrime K) :
    cubicWeilLocalMass v = representationGoodFactor (primeNorm v) 3 := by
  rw [cubicWeilLocalMass,Measure.real_def,groupHaar_U,ENNReal.toReal_ofReal
    (groupVolume_pos v).le,groupVolume_eq]

theorem cubicWeilLocalMass_product :
    (∏' v : FinitePrime K,cubicWeilLocalMass v) =
      ∏' v : FinitePrime K,representationGoodFactor (primeNorm v) 3 :=
  tprod_congr cubicWeilLocalMass_eq

end

/-- Weil normalization in dimension eight, using the Haar measures of the
actual restricted product and the complex-place correction. -/
def cubicWeilTamagawaMeasure (K : Type) [Field K] [NumberField K] :
    Measure (CubicWeilGroup K) :=
  ENNReal.ofReal ((∏' v : FinitePrime K,cubicWeilLocalMass v) /
    (Real.sqrt |(NumberField.discr K:ℝ)|)^8) • cubicWeilBaseMeasure K

theorem cubicWeilTamagawaMeasure_real (D : Set (CubicWeilGroup K)) :
    (cubicWeilTamagawaMeasure K).real D =
      (cubicWeilBaseMeasure K).real D *
        (∏' v : FinitePrime K,representationGoodFactor (primeNorm v) 3) /
          (Real.sqrt |(NumberField.discr K:ℝ)|)^8 := by
  have hp := (representationGoodFactor_product (K:=K) 3).2
  rw [Measure.real_def,cubicWeilTamagawaMeasure,cubicWeilLocalMass_product,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hp.le (pow_nonneg (Real.sqrt_nonneg _) _)),Measure.real_def]
  ring

/-- An exact system of representatives has the archimedean class-sum mass. -/
theorem cubicWeilDomain_mass
    (b : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) :
    ∃ D : Set (CubicWeilGroup K), MeasurableSet D ∧ cubicWeilRepresentativeSet D ∧
      (cubicWeilTamagawaMeasure K).real D = canonicalRatio K := by
  obtain ⟨D,hm,hd,hD⟩ := cubicWeilDomain_of_fundamental (fun q => (b q).F) (fun q => (b q).domain)
  refine ⟨D,hm,hd,?_⟩
  obtain ⟨C,_,hC,h⟩ := mixedMeasure_scale K
  have ht (q : CubicAdelicClass K) : weilGauge K (b q).F ≠ ⊤ := by
    rw [weilGauge_eq,h,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top hC (b q).finite)
  obtain ⟨r,hr,hw⟩ := CubicArchVolume.uniform_box (K:=K) 1 (by norm_num)
  have hdet := (hw r le_rfl).det
  rw [cubicWeilTamagawaMeasure_real,Measure.real_def,hD,ENNReal.tsum_toReal_eq ht,
    ←domain_canonical r hr hdet b,domain_weil r hr hdet]
  rfl

instance cubicWeilTamagawaMeasure_invariant :
    (cubicWeilTamagawaMeasure K).IsMulLeftInvariant := by
  unfold cubicWeilTamagawaMeasure cubicWeilBaseMeasure
  infer_instance

theorem cubicWeilDiagonal_countable : Countable (cubicWeilDiagonal (K:=K)).range := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable (Matrix (Fin 3) (Fin 3) K) := by
    change Countable (Fin 3→Fin 3→K)
    infer_instance
  let : Countable (GL (Fin 3) K) := Units.val_injective.countable
  let : Countable (PGL(Fin 3,K)) := ProjGenLinGroup.mk_surjective.countable
  let : Countable ((PGL(Fin 3,K))ᵐᵒᵖ) := MulOpposite.unop_injective.countable
  exact (Set.countable_range (cubicWeilDiagonal (K:=K))).to_subtype

theorem cubicWeilRepresentativeSet.fundamental {D : Set (CubicWeilGroup K)}
    (hd : cubicWeilRepresentativeSet D) (hm : MeasurableSet D) :
    IsFundamentalDomain (cubicWeilDiagonal (K:=K)).range D (cubicWeilTamagawaMeasure K) := by
  apply IsFundamentalDomain.mk' hm.nullMeasurableSet
  intro z
  obtain ⟨g,hg,hu⟩ := hd z
  refine ⟨⟨_,g,rfl⟩,hg,?_⟩
  rintro ⟨_,h,rfl⟩ hh
  exact Subtype.ext (congrArg cubicWeilDiagonal (hu h hh))

def cubicWeilCovolume (K : Type) [Field K] [NumberField K] : ℝ≥0∞ :=
  MeasureTheory.covolume (cubicWeilDiagonal (K:=K)).range (CubicWeilGroup K)
    (cubicWeilTamagawaMeasure K)

theorem cubicWeilRepresentativeSet.mass {D : Set (CubicWeilGroup K)}
    (hd : cubicWeilRepresentativeSet D) (hm : MeasurableSet D) :
    cubicWeilTamagawaMeasure K D = cubicWeilCovolume K := by
  let := cubicWeilDiagonal_countable (K:=K)
  exact ((hd.fundamental hm).covolume_eq_volume _).symm

theorem cubicWeilCovolume_formula (K : Type) [Field K] [NumberField K] :
    cubicWeilCovolume K =
      ENNReal.ofReal ((∏' v : FinitePrime K,cubicWeilLocalMass v) /
        (Real.sqrt |(NumberField.discr K:ℝ)|)^8) *
        ∑' q : CubicAdelicClass K,
          MeasureTheory.covolume (cubicBetaArchGroup (cubicAdelicNormalizedBeta q))
            (CubicArchGroup K) (weilGauge K) := by
  obtain ⟨D,hm,hd,hD⟩ := cubicWeilDomain_exists K
  rw [←hd.mass hm,cubicWeilTamagawaMeasure,Measure.smul_apply,smul_eq_mul,hD]

/-- The reduction domains only witness finiteness and identify the class sum. -/
theorem cubicWeilCovolume_eq (b : ∀ q : CubicAdelicClass K,BetaDomain (cubicAdelicNormalizedBeta q)) :
    cubicWeilCovolume K = ENNReal.ofReal (canonicalRatio K) := by
  obtain ⟨D,hm,hd,hD⟩ := cubicWeilDomain_mass b
  rw [←hd.mass hm,←hD,Measure.real_def]
  apply (ENNReal.ofReal_toReal _).symm
  intro ht
  have hp := canonicalRatio_pos b
  rw [←hD,Measure.real_def,ht,ENNReal.toReal_top] at hp
  exact lt_irrefl _ hp

theorem cubicWeilCovolume_positive (hO : CubicOrrSiegelCoverInput K) :
    0 < cubicWeilCovolume K ∧ cubicWeilCovolume K < ⊤ := by
  obtain ⟨b,_⟩ := cubicNormalizedDomains hO
  rw [cubicWeilCovolume_eq b]
  exact ⟨ENNReal.ofReal_pos.mpr (canonicalRatio_pos b),ENNReal.ofReal_lt_top⟩

/-- All determinant-regular windows and all reduction domains give the
same covolume for the action of the actual rational diagonal. -/
theorem cubicDomainScale_covolume (d : ℝ) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (b : ∀ q : CubicAdelicClass K,BetaDomain (cubicAdelicNormalizedBeta q)) :
    cubicDomainScale d b * pairScale K d = (cubicWeilCovolume K).toReal := by
  rw [cubicWeilCovolume_eq b,ENNReal.toReal_ofReal (canonicalRatio_pos b).le,
    domain_canonical d hd hdet b]

end SelmerRank.CubicPoint
