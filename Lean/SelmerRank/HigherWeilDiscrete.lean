import SelmerRank.HigherWeilClasses
import SelmerRank.WeilExtension
import SelmerRank.PfaffianWeilLocal

/-! Discreteness from scalar-invariant coefficients of a matrix pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5400
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilDiscrete
open CubicWeilFinite WeilExtension
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

section Criterion
variable {G H ι : Type} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Finite ι]

theorem integral_mem (x : K)
    (hx : ∀ v : FinitePrime K, localValuation v (algebraMap K (LocalField v) x) ≤ 1) :
    x ∈ (1 : IdealUnit K).val := by
  rw [fractionalIdeal_mem_iff_orders _ (1 : IdealUnit K).ne_zero]
  by_cases h : x = 0
  · exact Or.inl h
  refine Or.inr fun v => ?_
  have hn := hx v
  rw [localValuation_algebraMap_exp v h,←WithZero.exp_zero,WithZero.exp_le_exp] at hn
  rw [Units.val_one,FractionalIdeal.count_one]
  omega

omit [NumberField K] [Group H] [IsTopologicalGroup H] in
theorem pack_continuous (f : ∀ v : InfinitePlace K, H → v.Completion)
    (hf : ∀ v, Continuous (f v)) :
    Continuous (fun x => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => f v x)) := by
  apply Continuous.prodMk
  · exact continuous_pi fun v => (Completion.isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
      (hf v.val)
  · exact continuous_pi fun v => (Completion.isometry_extensionEmbedding v.val).continuous.comp (hf v.val)

theorem criterion (φ : G →* H) {U : Set H} (hU : IsOpen U) (h1 : 1 ∈ U)
    (f : G → ι → K) (F : H → ι → mixedSpace K) (hc : ∀ i, Continuous (fun y => F y i))
    (ha : ∀ g i, F (φ g) i = mixedEmbedding K (f g i))
    (hi : ∀ g, φ g ∈ U → ∀ i (v : FinitePrime K), localValuation v (algebraMap K (LocalField v) (f g i)) ≤ 1)
    (hs : ∀ g, f g = f 1 → g = 1) :
    Function.Injective φ ∧ DiscreteTopology φ.range := by
  let L := idealLattice K (1 : IdealUnit K)
  have hl (g : G) (hg : φ g ∈ U) (i : ι) : F (φ g) i ∈ L := by
    rw [ha,mem_idealLattice]
    exact ⟨f g i,integral_mem _ (hi g hg i),rfl⟩
  let a (i : ι) : L := ⟨F (φ 1) i,hl 1 (by simpa using h1) i⟩
  choose V hV he using fun i => isOpen_induced_iff.mp (isOpen_discrete ({a i} : Set L))
  let W := U ∩ ⋂ i, (fun y => F y i) ⁻¹' V i
  have ho : IsOpen W := hU.inter (isOpen_iInter_of_finite fun i => (hV i).preimage (hc i))
  have hw : (1:H) ∈ W := by
    refine ⟨h1,mem_iInter.mpr fun i => ?_⟩
    have h : a i ∈ (Subtype.val ⁻¹' V i : Set L) := by rw [he]; exact rfl
    change F (φ 1) i ∈ V i at h
    rw [map_one] at h
    exact h
  have hx (g : G) (hg : φ g ∈ W) : g = 1 := by
    refine hs g (funext fun i => ?_)
    let b : L := ⟨F (φ g) i,hl g hg.1 i⟩
    have h : b ∈ (Subtype.val ⁻¹' V i : Set L) := mem_iInter.mp hg.2 i
    rw [he] at h
    have he' : F (φ g) i = F (φ 1) i := congrArg Subtype.val (show b = a i from h)
    rw [ha,ha] at he'
    exact mixedEmbedding_injective K he'
  constructor
  · intro g g' h
    exact inv_mul_eq_one.mp (hx _ (by rw [map_mul,map_inv,h,inv_mul_cancel]; exact hw))
  · apply discreteTopology_iff_isOpen_singleton_one.mpr
    have he' : ({1} : Set φ.range) = Subtype.val ⁻¹' W := by
      ext x
      constructor
      · rintro rfl
        exact hw
      · intro h
        obtain ⟨g,hg⟩ := x.property
        have h' : g = 1 := hx g (by rw [hg]; exact h)
        exact Subtype.ext (hg.symm.trans (by rw [h',map_one]; rfl))
    rw [he']
    exact ho.preimage continuous_subtype_val

theorem exact_domain [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (φ : G →* H) (hφ : Function.Injective φ) [DiscreteTopology φ.range] :
    ∃ D : Set H, MeasurableSet D ∧ RightDomain φ D := by
  obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows φ.range
  let D := subgroupFundamentalSet φ.range U
  have hD : MeasurableSet D := subgroupFundamentalSet_measurable φ.range U hU
  refine ⟨Inv.inv ⁻¹' D,hD.preimage measurable_inv,fun x => ?_⟩
  obtain ⟨a,ha,hu⟩ := subgroupFundamentalSet_existsUnique φ.range U hcov hsep x⁻¹
  obtain ⟨g,hg⟩ := a.property
  refine ⟨g⁻¹,?_,?_⟩
  · change (x * φ g⁻¹)⁻¹ ∈ D
    rw [_root_.mul_inv_rev,map_inv,inv_inv,hg]
    exact ha
  · intro b hb
    change (x * φ b)⁻¹ ∈ D at hb
    rw [_root_.mul_inv_rev,←map_inv] at hb
    have h := hu ⟨φ b⁻¹,b⁻¹,rfl⟩ hb
    have h' : φ b⁻¹ = φ g := (congrArg Subtype.val h).trans hg.symm
    simpa only [inv_inv] using congrArg Inv.inv (hφ h')

end Criterion

section Entries
variable {F E : Type} [Field F] [Field E] {r s : ℕ} [NeZero r] [NeZero s]

abbrev Index (r s : ℕ) := (Fin r × Fin r) ⊕ (Fin s × Fin s)

/-- A is the weight -2 matrix and B the weight 1 matrix. -/
def entries (A : GL (Fin r) F) (B : GL (Fin s) F) : Index r s → F
  | .inl (i,j) => A.val i j * B.val 0 0 * B.val 0 0
  | .inr (i,j) => A.val 0 0 * B.val 0 0 * B.val i j

theorem entries_scalar (A : GL (Fin r) F) (B : GL (Fin s) F) (t : Fˣ) :
    entries (A * GeneralLinearGroup.scalar (Fin r) (t^(-2:ℤ)))
      (B * GeneralLinearGroup.scalar (Fin s) (t^(1:ℤ))) = entries A B := by
  funext i
  rcases i with ⟨i,j⟩|⟨i,j⟩ <;>
    simp only [entries,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      Matrix.mul_diagonal,zpow_one,show t^(-2:ℤ) = (t^2)⁻¹ by simp,
      Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val] <;>
    field_simp

theorem entries_one (A : GL (Fin r) F) (B : GL (Fin s) F)
    (h : entries A B = entries 1 1) :
    ∃ t : Fˣ, A = GeneralLinearGroup.scalar (Fin r) (t^(-2:ℤ)) ∧
      B = GeneralLinearGroup.scalar (Fin s) (t^(1:ℤ)) := by
  have he : A.val 0 0 * B.val 0 0 * B.val 0 0 = 1 := by
    simpa [entries] using congrFun h (.inl (0,0))
  have hb : B.val 0 0 ≠ 0 := by intro hn; simp [hn] at he
  let t := Units.mk0 (B.val 0 0) hb
  refine ⟨t,Units.ext ?_,Units.ext ?_⟩
  · ext i j
    have hh := congrFun h (.inl (i,j))
    simp only [entries,Units.val_one,Matrix.one_apply,ite_true,mul_one] at hh
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,
      show t^(-2:ℤ) = (t^2)⁻¹ by simp,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val]
    change A.val i j = if i = j then (B.val 0 0 ^ 2)⁻¹ else 0
    split_ifs at hh ⊢
    · apply mul_right_cancel₀ (pow_ne_zero 2 hb)
      rw [inv_mul_cancel₀ (pow_ne_zero 2 hb),pow_two,←mul_assoc,hh]
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hb)).resolve_right hb
  · ext i j
    have hh := congrFun h (.inr (i,j))
    simp only [entries,Units.val_one,Matrix.one_apply,ite_true,one_mul] at hh
    have ha : A.val 0 0 * B.val 0 0 ≠ 0 := by intro hn; rw [hn,zero_mul] at he; exact zero_ne_one he
    rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,zpow_one]
    apply mul_left_cancel₀ ha
    rw [hh]
    split_ifs
    · exact he.symm
    · exact (mul_zero _).symm

theorem entries_map (A : GL (Fin r) F) (B : GL (Fin s) F) (φ : F →+* E) (i : Index r s) :
    entries (GeneralLinearGroup.map φ A) (GeneralLinearGroup.map φ B) i = φ (entries A B i) := by
  rcases i with ⟨i,j⟩|⟨i,j⟩ <;> simp [entries,GeneralLinearGroup.map_apply]

theorem entries_integral (v : FinitePrime K) {A : GL (Fin r) (LocalField v)}
    {B : GL (Fin s) (LocalField v)} (hA : localGL v A.val) (hB : localGL v B.val)
    (i : Index r s) : localValuation v (entries A B i) ≤ 1 := by
  have h (a b c : LocalField v) (ha : localValuation v a ≤ 1)
      (hb : localValuation v b ≤ 1) (hc : localValuation v c ≤ 1) :
      localValuation v (a*b*c) ≤ 1 := by
    rw [map_mul,map_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by simp)) (by simp)).trans
      (by rw [one_mul]; exact (mul_le_mul_of_nonneg_right hb (by simp)).trans (by rwa [one_mul]))
  rcases i with ⟨i,j⟩|⟨i,j⟩
  · exact h _ _ _ (hA.1 i j) (hB.1 0 0) (hB.1 0 0)
  · exact h _ _ _ (hA.1 0 0) (hB.1 0 0) (hB.1 i j)

theorem entries_continuous [TopologicalSpace F] [IsTopologicalRing F]
    {X : Type} [TopologicalSpace X] {A : X → GL (Fin r) F} {B : X → GL (Fin s) F}
    (hA : Continuous A) (hB : Continuous B) (i : Index r s) :
    Continuous (fun x => entries (A x) (B x) i) := by
  have ha := Units.continuous_val.comp hA
  have hb := Units.continuous_val.comp hB
  rcases i with ⟨i,j⟩|⟨i,j⟩
  · exact ((ha.matrix_elem i j).mul (hb.matrix_elem 0 0)).mul (hb.matrix_elem 0 0)
  · exact ((ha.matrix_elem 0 0).mul (hb.matrix_elem 0 0)).mul (hb.matrix_elem i j)

end Entries

end SelmerRank.HigherWeilDiscrete
