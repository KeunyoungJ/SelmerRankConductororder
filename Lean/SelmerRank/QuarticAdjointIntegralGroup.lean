import SelmerRank.QuarticArchHaar
import SelmerRank.QuarticAdelicUpper
import SelmerRank.QuarticAdjointTopology
import Mathlib.LinearAlgebra.Matrix.StdBasis

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory
open scoped Classical NumberField nonZeroDivisors MatrixGroups Topology ENNReal Pointwise

section
namespace SelmerRank
variable {F : Type} [Field F]

theorem quarticUpperGL_inv (t : Fˣ) (b : F) :
    (quarticUpperGL t b)⁻¹ = quarticUpperGL t⁻¹ (-((t⁻¹:Fˣ):F)*b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [quarticUpperGL_mul, mul_inv_cancel]
  simp only [neg_mul,mul_neg,←mul_assoc,Units.mul_inv,one_mul,neg_add_cancel,quarticUpperGL_one]

theorem quarticUpper_adjoint_entries (t : Fˣ) (b : F) :
    projectiveAdjoint (quarticUpperPGL t b).unop (Matrix.single 0 1 1) 0 1 = t.val ∧
    projectiveAdjoint (quarticUpperPGL t b).unop (Matrix.single 1 0 1) 1 0 = (t⁻¹:Fˣ).val ∧
    projectiveAdjoint (quarticUpperPGL t b).unop (Matrix.single 1 1 1) 0 1 = b := by
  simp only [quarticUpperPGL,unop_op,projectiveAdjoint_mk,glAdjoint,quarticUpperGL_inv,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]
  simp [quarticUpperGL]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localQuarticAdjoint_integral_of_basis (g : LocalQuarticPGL v)
    (h : ∀ i j r s, localValuation v (projectiveAdjoint g.unop (Matrix.single i j 1) r s) ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) (LocalField v)) (hX : ∀ i j,localValuation v (X i j) ≤ 1) :
    ∀ r s,localValuation v (projectiveAdjoint g.unop X r s) ≤ 1 := by
  have he : projectiveAdjoint g.unop X=
      ∑ i,∑ j, (X i j) • projectiveAdjoint g.unop (Matrix.single i j 1) := by
    calc
      _ = projectiveAdjoint g.unop (∑ i,∑ j, Matrix.single i j (X i j)) :=
        congrArg (projectiveAdjoint g.unop) (Matrix.matrix_eq_sum_single X)
      _ = ∑ i,∑ j,projectiveAdjoint g.unop (Matrix.single i j (X i j)) := by
        simp only [projectiveAdjoint,glAdjoint,Matrix.mul_sum,Matrix.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [←projectiveAdjoint_smul]
        congr 1
        ext r s
        simp [Matrix.single_apply]
  intro r s
  rw [he]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply (LocalIntegers v).sum_mem
  intro i _
  apply (LocalIntegers v).sum_mem
  intro j _
  exact (LocalIntegers v).mul_mem _ _ (hX i j) (h i j r s)

theorem localQuarticU_iff_adjoint (g : LocalQuarticPGL v) :
    g ∈ localQuarticU v ↔
      ∀ i j r s,localValuation v (projectiveAdjoint g.unop (Matrix.single i j 1) r s) ≤ 1 := by
  have hX (i j a b : Fin 2) : localValuation v ((Matrix.single i j (1:LocalField v)) a b)≤1 := by
    simp only [Matrix.single_apply]
    split_ifs <;> simp
  constructor
  · exact fun hg i j => localQuarticU_adjoint_integral v g hg _ (hX i j)
  · intro h
    obtain ⟨t,b,u,hu,he,_⟩ := localQuarticUpper_decomp v g
    have hh (i j r s : Fin 2) :
        localValuation v (projectiveAdjoint (quarticUpperPGL t b).unop (Matrix.single i j 1) r s) ≤ 1 := by
      have h₁ := localQuarticU_adjoint_integral v u⁻¹ ((localQuarticU v).inv_mem hu) _ (hX i j)
      have h₂ := localQuarticAdjoint_integral_of_basis v g h _ h₁ r s
      rw [←projectiveAdjoint_mul,←unop_mul,he,inv_mul_cancel_left] at h₂
      exact h₂
    obtain ⟨h₁,h₂,h₃⟩ := quarticUpper_adjoint_entries t b
    have ht := hh 0 1 0 1
    have ht' := hh 1 0 1 0
    have hb := hh 1 1 0 1
    rw [h₁] at ht
    rw [h₂,Units.val_inv_eq_inv_val,map_inv₀] at ht'
    rw [h₃] at hb
    have hp := (localValuation v).pos_iff.mpr t.ne_zero
    rw [he]
    exact (localQuarticU v).mul_mem hu
      (localQuarticUpper_mem v t b (le_antisymm ht ((inv_le_one₀ hp).mp ht')) hb)

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem integral_iff_finitePrimes_unitBall (x : K) :
    (∃ y : 𝓞 K, algebraMap (𝓞 K) K y = x) ↔
      ∀ v : FinitePrime K, localValuation v (algebraMap K (LocalField v) x) ≤ 1 := by
  rw [←FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K)),fractionalIdeal_mem_iff_orders _ one_ne_zero]
  by_cases hx : x=0
  · simp [hx]
  rw [or_iff_right hx]
  apply forall_congr'
  intro v
  rw [FractionalIdeal.count_one,localValuation_algebraMap_exp v hx,←WithZero.exp_zero,
    WithZero.exp_le_exp]
  omega

def quarticAdjointIntegralGroup (K : Type) [Field K] [NumberField K] :
    Subgroup ((PGL(Fin 2,K))ᵐᵒᵖ) :=
  (quarticAdelicU (K:=K)).comap quarticAdelicDiagonal

/-- The compact-open preimage is the integral subgroup of the faithful
conjugation action on the matrix lattice. The inverse also preserves
the lattice by subgroup closure. -/
theorem quarticAdjointIntegralGroup_iff (g : (PGL(Fin 2,K))ᵐᵒᵖ) :
    g ∈ quarticAdjointIntegralGroup K ↔ ∀ i j r s : Fin 2,
      ∃ y : 𝓞 K, algebraMap (𝓞 K) K y =
        projectiveAdjoint g.unop (Matrix.single i j 1) r s := by
  have he (v : FinitePrime K) (i j r s : Fin 2) :
      algebraMap K (LocalField v) (projectiveAdjoint g.unop (Matrix.single i j 1) r s) =
        projectiveAdjoint (rationalQuarticLocalMap v g).unop (Matrix.single i j 1) r s := by
    have h := projectiveAdjoint_map (algebraMap K (LocalField v)) g.unop (Matrix.single i j 1)
    rw [Matrix.map_single,map_one] at h
    exact congrFun (congrFun h r) s
  change (∀ v : FinitePrime K, rationalQuarticLocalMap v g ∈ localQuarticU v) ↔ _
  simp_rw [localQuarticU_iff_adjoint, integral_iff_finitePrimes_unitBall,he]
  exact ⟨fun h i j r s v => h v i j r s, fun h v i j r s => h i j r s v⟩

theorem quarticAdjointIntegralGroup_lattice (g : (PGL(Fin 2,K))ᵐᵒᵖ) :
    g ∈ quarticAdjointIntegralGroup K ↔ ∀ X : Matrix (Fin 2) (Fin 2) (𝓞 K),
      ∃ Y : Matrix (Fin 2) (Fin 2) (𝓞 K),
        Y.map (algebraMap (𝓞 K) K) = projectiveAdjoint g.unop (X.map (algebraMap (𝓞 K) K)) := by
  constructor
  · intro hg X
    let ι := algebraMap (𝓞 K) K
    have he (i j : Fin 2) : ∃ y : 𝓞 K, ι y = projectiveAdjoint g.unop (X.map ι) i j := by
      apply (integral_iff_finitePrimes_unitBall _).mpr
      intro v
      let φ := algebraMap K (LocalField v)
      have hX (a b : Fin 2) : localValuation v (((X.map ι).map φ) a b) ≤ 1 :=
        (integral_iff_finitePrimes_unitBall _).mp ⟨X a b,rfl⟩ v
      have hv : rationalQuarticLocalMap v g ∈ localQuarticU v := hg v
      have h := localQuarticU_adjoint_integral v _ hv _ hX i j
      have he := congrFun (congrFun (projectiveAdjoint_map φ g.unop (X.map ι)) i) j
      change localValuation v ((projectiveAdjoint g.unop (X.map ι)).map φ i j) ≤ 1
      rw [he]
      exact h
    choose Y hY using he
    exact ⟨Y,Matrix.ext hY⟩
  · intro h
    apply (quarticAdjointIntegralGroup_iff g).mpr
    intro i j r s
    obtain ⟨Y,hY⟩ := h (Matrix.single i j 1)
    rw [Matrix.map_single,map_one] at hY
    exact ⟨Y r s,congrFun (congrFun hY r) s⟩

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- In the opposite group the faithful representation uses the inverse.
The stabilizer of the order is unchanged. -/
def quarticAdjointRationalRepresentation (K : Type) [Field K] [NumberField K] :
    ((PGL(Fin 2,K))ᵐᵒᵖ) →* (Matrix (Fin 2) (Fin 2) K ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) K) where
  toFun g := LinearEquiv.restrictScalars ℚ (S:=K) {
    toFun := projectiveAdjoint g.unop⁻¹
    invFun := projectiveAdjoint g.unop
    map_add' := projectiveAdjoint_add _
    map_smul' := projectiveAdjoint_smul _
    left_inv := by
      intro X
      rw [←projectiveAdjoint_mul,mul_inv_cancel,projectiveAdjoint_one]
    right_inv := by
      intro X
      rw [←projectiveAdjoint_mul,inv_mul_cancel,projectiveAdjoint_one] }
  map_one' := by
    apply LinearEquiv.ext
    intro X
    change projectiveAdjoint ((1 : (PGL(Fin 2,K))ᵐᵒᵖ).unop)⁻¹ X = X
    rw [unop_one,inv_one,projectiveAdjoint_one]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro X
    change projectiveAdjoint (g*h).unop⁻¹ X = projectiveAdjoint g.unop⁻¹ (projectiveAdjoint h.unop⁻¹ X)
    rw [unop_mul,_root_.mul_inv_rev,projectiveAdjoint_mul]

theorem quarticAdjointRationalRepresentation_injective :
    Function.Injective (quarticAdjointRationalRepresentation K) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have he : g.unop⁻¹ = 1 := by
    apply projectiveAdjoint_eq_one_of_all
    intro X
    exact congrArg (fun a : Matrix (Fin 2) (Fin 2) K ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) K => a X) hg
  exact unop_injective (inv_eq_one.mp he)

def quarticAdjointMatrixOrder (K : Type) [Field K] [NumberField K] :=
  Set.range (fun X : Matrix (Fin 2) (Fin 2) (𝓞 K) => X.map (algebraMap (𝓞 K) K))

theorem quarticAdjointIntegralGroup_stabilizer (g : (PGL(Fin 2,K))ᵐᵒᵖ) :
    g ∈ quarticAdjointIntegralGroup K ↔ quarticAdjointRationalRepresentation K g ''
      quarticAdjointMatrixOrder K = quarticAdjointMatrixOrder K := by
  constructor
  · intro hg
    ext X
    constructor
    · rintro ⟨_,⟨Y,rfl⟩,rfl⟩
      exact (quarticAdjointIntegralGroup_lattice g⁻¹).mp
        ((quarticAdjointIntegralGroup K).inv_mem hg) Y
    · rintro ⟨Y,rfl⟩
      refine ⟨_,(quarticAdjointIntegralGroup_lattice g).mp hg Y,?_⟩
      change projectiveAdjoint g.unop⁻¹ (projectiveAdjoint g.unop _) = _
      rw [←projectiveAdjoint_mul,inv_mul_cancel,projectiveAdjoint_one]
  · intro he
    rw [←Subgroup.inv_mem_iff,quarticAdjointIntegralGroup_lattice]
    intro X
    change quarticAdjointRationalRepresentation K g (X.map (algebraMap (𝓞 K) K))
      ∈ quarticAdjointMatrixOrder K
    rw [←he]
    exact Set.mem_image_of_mem _ ⟨X,rfl⟩

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticAdjointMatrixOrder_eq_span :
    quarticAdjointMatrixOrder K =
      ↑(Submodule.span ℤ (Set.range ((integralBasis K).matrix (Fin 2) (Fin 2)))) := by
  let L : Matrix (Fin 2) (Fin 2) (𝓞 K) →ₗ[ℤ] Matrix (Fin 2) (Fin 2) K :=
    (algebraMap (𝓞 K) K).toAddMonoidHom.toIntLinearMap.mapMatrix
  let B := (RingOfIntegers.basis K).matrix (Fin 2) (Fin 2)
  have he : L ∘ B = ((integralBasis K).matrix (Fin 2) (Fin 2)) := by
    funext ⟨i,j,k⟩
    unfold B
    rw [Function.comp_apply,Module.Basis.matrix_apply,Module.Basis.matrix_apply,
      integralBasis_apply]
    exact Matrix.map_single _ _ _ _
  change ((LinearMap.range L) : Set (Matrix (Fin 2) (Fin 2) K)) = _
  rw [←he,Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top]

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

section
variable {G L : Type} [Group G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

theorem compact_open_finite_right_cosets (φ : G →* L) (A B : Subgroup L)
    (hA : IsCompact (A : Set L)) (hB : IsOpen (B : Set L)) :
    ∃ D : Finset G, ∀ g ∈ A.comap φ, ∃ d ∈ D, g * d⁻¹ ∈ B.comap φ := by
  let W (x : L) := (fun y => y*x⁻¹) ⁻¹' (B : Set L)
  have hw (x : L) : IsOpen (W x) := hB.preimage (continuous_id.mul continuous_const)
  have hsub : (A : Set L) ⊆ ⋃ x, W x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,show x*x⁻¹ ∈ B by simp⟩
  obtain ⟨T,hT⟩ := hA.elim_finite_subcover W hw hsub
  have hex (x : L) : ∃ d : G, ∀ g : G, φ g ∈ W x → φ d ∈ W x := by
    by_cases h : ∃ g : G, φ g ∈ W x
    · obtain ⟨d,hd⟩ := h
      exact ⟨d,fun _ _ => hd⟩
    · exact ⟨1,fun g hg => (h ⟨g,hg⟩).elim⟩
  choose d hd using hex
  refine ⟨T.image d,?_⟩
  intro g hg
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hT (show φ g ∈ A from hg))
  obtain ⟨ht,hm⟩ := Set.mem_iUnion.mp hx
  refine ⟨d x,Finset.mem_image_of_mem _ ht,?_⟩
  have hg' : φ g * x⁻¹ ∈ B := hm
  have hd' : φ (d x) * x⁻¹ ∈ B := hd x g hm
  change φ (g * (d x)⁻¹) ∈ B
  rw [map_mul,map_inv,show φ g * (φ (d x))⁻¹ = φ g*x⁻¹*(φ (d x)*x⁻¹)⁻¹ by group]
  exact B.mul_mem hg' (B.inv_mem hd')

theorem compact_open_beta_cosets (φ : G →* L) (U : Subgroup L)
    (hc : IsCompact (U : Set L)) (ho : IsOpen (U : Set L)) (α β : L) :
    ∃ D : Finset G, ∀ g ∈ betaSubgroup φ U α, ∃ d ∈ D, g*d⁻¹ ∈ betaSubgroup φ U β := by
  let V (x : L) := U.comap (MulAut.conj x).toMonoidHom
  have hV (x : L) : (V x : Set L) = (fun l => x*l*x⁻¹) ⁻¹' (U : Set L) := rfl
  have hα : IsCompact (V α : Set L) := by
    rw [hV]
    exact ((Homeomorph.mulLeft α).trans (Homeomorph.mulRight α⁻¹)).isCompact_preimage.mpr hc
  have hβ : IsOpen (V β : Set L) := by
    rw [hV]
    exact ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  exact compact_open_finite_right_cosets φ (V α) (V β) hα hβ

end

theorem quarticBetaGroup_finite_cosets (q : QuarticAdelicClass K) :
    ∃ D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ), ∀ g ∈ quarticAdjointIntegralGroup K,
      ∃ d ∈ D, g*d⁻¹ ∈ quarticBetaGroup q := by
  obtain ⟨D,hD⟩ := compact_open_beta_cosets quarticAdelicDiagonal quarticAdelicU
    quarticAdelicU_isCompact quarticAdelicU_isOpen 1 (quarticAdelicNormalizedBeta q)
  refine ⟨D,fun g hg => hD g ?_⟩
  change 1 * quarticAdelicDiagonal g * (1:QuarticFiniteAdeles K)⁻¹ ∈ quarticAdelicU
  rw [one_mul,inv_one,mul_one]
  exact hg

theorem quarticAdjointIntegralGroup_finite_cosets (q : QuarticAdelicClass K) :
    ∃ D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ), ∀ g ∈ quarticBetaGroup q,
      ∃ d ∈ D, g*d⁻¹ ∈ quarticAdjointIntegralGroup K := by
  obtain ⟨D,hD⟩ := compact_open_beta_cosets quarticAdelicDiagonal quarticAdelicU
    quarticAdelicU_isCompact quarticAdelicU_isOpen (quarticAdelicNormalizedBeta q) 1
  refine ⟨D,?_⟩
  intro g hg
  obtain ⟨d,hd,h⟩ := hD g hg
  change 1 * quarticAdelicDiagonal (g*d⁻¹) * (1:QuarticFiniteAdeles K)⁻¹ ∈ quarticAdelicU at h
  rw [one_mul,inv_one,mul_one] at h
  exact ⟨d,hd,h⟩

end SelmerRank
end
