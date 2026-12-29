import SelmerRank.CubicAdjoint

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.mixedEmbedding
open scoped Classical MatrixGroups NumberField Topology

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicAdjointIntegralGroup (K : Type) [Field K] [NumberField K] :
    Subgroup ((PGL(Fin 3,K))ᵐᵒᵖ) :=
  (cubicAdelicU (K:=K)).comap cubicAdelicDiagonal

/-- The compact-open preimage is the integral subgroup of the faithful
conjugation action on the matrix lattice. The inverse also preserves
the lattice by subgroup closure. -/
theorem cubicAdjointIntegralGroup_iff (g : (PGL(Fin 3,K))ᵐᵒᵖ) :
    g ∈ cubicAdjointIntegralGroup K ↔ ∀ i j r s : Fin 3,
      ∃ y : 𝓞 K, algebraMap (𝓞 K) K y =
        cubicAdjoint g.unop (Matrix.single i j 1) r s := by
  have he (v : FinitePrime K) (i j r s : Fin 3) :
      algebraMap K (LocalField v) (cubicAdjoint g.unop (Matrix.single i j 1) r s) =
        cubicAdjoint (rationalCubicLocalMap v g).unop (Matrix.single i j 1) r s := by
    have h := cubicAdjoint_map (algebraMap K (LocalField v)) g.unop (Matrix.single i j 1)
    rw [Matrix.map_single,map_one] at h
    exact congrFun (congrFun h r) s
  change (∀ v : FinitePrime K, rationalCubicLocalMap v g ∈ localCubicU v) ↔ _
  simp_rw [localCubicU_iff_adjoint, integral_iff_finitePrimes_unitBall,he]
  exact ⟨fun h i j r s v => h v i j r s, fun h v i j r s => h i j r s v⟩

theorem cubicAdjointIntegralGroup_lattice (g : (PGL(Fin 3,K))ᵐᵒᵖ) :
    g ∈ cubicAdjointIntegralGroup K ↔ ∀ X : Matrix (Fin 3) (Fin 3) (𝓞 K),
      ∃ Y : Matrix (Fin 3) (Fin 3) (𝓞 K),
        Y.map (algebraMap (𝓞 K) K) = cubicAdjoint g.unop (X.map (algebraMap (𝓞 K) K)) := by
  constructor
  · intro hg X
    let ι := algebraMap (𝓞 K) K
    have he (i j : Fin 3) : ∃ y : 𝓞 K, ι y = cubicAdjoint g.unop (X.map ι) i j := by
      apply (integral_iff_finitePrimes_unitBall _).mpr
      intro v
      let φ := algebraMap K (LocalField v)
      have hX (a b : Fin 3) : localValuation v (((X.map ι).map φ) a b) ≤ 1 :=
        (integral_iff_finitePrimes_unitBall _).mp ⟨X a b,rfl⟩ v
      have hv : rationalCubicLocalMap v g ∈ localCubicU v := hg v
      have h := localCubicU_adjoint_integral v _ hv _ hX i j
      have he := congrFun (congrFun (cubicAdjoint_map φ g.unop (X.map ι)) i) j
      change localValuation v ((cubicAdjoint g.unop (X.map ι)).map φ i j) ≤ 1
      rw [he]
      exact h
    choose Y hY using he
    exact ⟨Y,Matrix.ext hY⟩
  · intro h
    apply (cubicAdjointIntegralGroup_iff g).mpr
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
def cubicAdjointRationalRepresentation (K : Type) [Field K] [NumberField K] :
    ((PGL(Fin 3,K))ᵐᵒᵖ) →* (Matrix (Fin 3) (Fin 3) K ≃ₗ[ℚ] Matrix (Fin 3) (Fin 3) K) where
  toFun g := LinearEquiv.restrictScalars ℚ (S:=K) {
    toFun := cubicAdjoint g.unop⁻¹
    invFun := cubicAdjoint g.unop
    map_add' := cubicAdjoint_add _
    map_smul' := cubicAdjoint_smul _
    left_inv := by
      intro X
      rw [←cubicAdjoint_mul,mul_inv_cancel,cubicAdjoint_one]
    right_inv := by
      intro X
      rw [←cubicAdjoint_mul,inv_mul_cancel,cubicAdjoint_one] }
  map_one' := by
    apply LinearEquiv.ext
    intro X
    change cubicAdjoint ((1 : (PGL(Fin 3,K))ᵐᵒᵖ).unop)⁻¹ X = X
    rw [unop_one,inv_one,cubicAdjoint_one]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro X
    change cubicAdjoint (g*h).unop⁻¹ X = cubicAdjoint g.unop⁻¹ (cubicAdjoint h.unop⁻¹ X)
    rw [unop_mul,_root_.mul_inv_rev,cubicAdjoint_mul]

theorem cubicAdjointRationalRepresentation_injective :
    Function.Injective (cubicAdjointRationalRepresentation K) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have he : g.unop⁻¹ = 1 := by
    apply cubicAdjoint_eq_one_of_all
    intro X
    exact congrArg (fun a : Matrix (Fin 3) (Fin 3) K ≃ₗ[ℚ] Matrix (Fin 3) (Fin 3) K => a X) hg
  exact unop_injective (inv_eq_one.mp he)

def cubicAdjointMatrixOrder (K : Type) [Field K] [NumberField K] :=
  Set.range (fun X : Matrix (Fin 3) (Fin 3) (𝓞 K) => X.map (algebraMap (𝓞 K) K))

theorem cubicAdjointIntegralGroup_stabilizer (g : (PGL(Fin 3,K))ᵐᵒᵖ) :
    g ∈ cubicAdjointIntegralGroup K ↔ cubicAdjointRationalRepresentation K g ''
      cubicAdjointMatrixOrder K = cubicAdjointMatrixOrder K := by
  constructor
  · intro hg
    ext X
    constructor
    · rintro ⟨_,⟨Y,rfl⟩,rfl⟩
      exact (cubicAdjointIntegralGroup_lattice g⁻¹).mp
        ((cubicAdjointIntegralGroup K).inv_mem hg) Y
    · rintro ⟨Y,rfl⟩
      refine ⟨_,(cubicAdjointIntegralGroup_lattice g).mp hg Y,?_⟩
      change cubicAdjoint g.unop⁻¹ (cubicAdjoint g.unop _) = _
      rw [←cubicAdjoint_mul,inv_mul_cancel,cubicAdjoint_one]
  · intro he
    rw [←Subgroup.inv_mem_iff,cubicAdjointIntegralGroup_lattice]
    intro X
    change cubicAdjointRationalRepresentation K g (X.map (algebraMap (𝓞 K) K))
      ∈ cubicAdjointMatrixOrder K
    rw [←he]
    exact Set.mem_image_of_mem _ ⟨X,rfl⟩

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cubicAdjointMatrixOrder_eq_span :
    cubicAdjointMatrixOrder K =
      ↑(Submodule.span ℤ (Set.range ((integralBasis K).matrix (Fin 3) (Fin 3)))) := by
  let L : Matrix (Fin 3) (Fin 3) (𝓞 K) →ₗ[ℤ] Matrix (Fin 3) (Fin 3) K :=
    (algebraMap (𝓞 K) K).toAddMonoidHom.toIntLinearMap.mapMatrix
  let B := (RingOfIntegers.basis K).matrix (Fin 3) (Fin 3)
  have he : L ∘ B = ((integralBasis K).matrix (Fin 3) (Fin 3)) := by
    funext ⟨i,j,k⟩
    unfold B
    rw [Function.comp_apply,Module.Basis.matrix_apply,Module.Basis.matrix_apply,
      integralBasis_apply]
    exact Matrix.map_single _ _ _ _
  change ((LinearMap.range L) : Set (Matrix (Fin 3) (Fin 3) K)) = _
  rw [←he,Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top]

end SelmerRank
end


section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicBetaGroup (β : CubicFiniteAdeles K) : Subgroup ((PGL(Fin 3,K))ᵐᵒᵖ) :=
  betaSubgroup cubicAdelicDiagonal cubicAdelicU β

theorem cubicBetaGroup_finite_cosets (q : CubicFiniteAdeles K) :
    ∃ D : Finset ((PGL(Fin 3,K))ᵐᵒᵖ), ∀ g ∈ cubicAdjointIntegralGroup K,
      ∃ d ∈ D, g*d⁻¹ ∈ cubicBetaGroup q := by
  obtain ⟨D,hD⟩ := compact_open_beta_cosets cubicAdelicDiagonal cubicAdelicU
    cubicAdelicU_isCompact cubicAdelicU_isOpen 1 (q)
  refine ⟨D,fun g hg => hD g ?_⟩
  change 1 * cubicAdelicDiagonal g * (1:CubicFiniteAdeles K)⁻¹ ∈ cubicAdelicU
  rw [one_mul,inv_one,mul_one]
  exact hg

theorem cubicAdjointIntegralGroup_finite_cosets (q : CubicFiniteAdeles K) :
    ∃ D : Finset ((PGL(Fin 3,K))ᵐᵒᵖ), ∀ g ∈ cubicBetaGroup q,
      ∃ d ∈ D, g*d⁻¹ ∈ cubicAdjointIntegralGroup K := by
  obtain ⟨D,hD⟩ := compact_open_beta_cosets cubicAdelicDiagonal cubicAdelicU
    cubicAdelicU_isCompact cubicAdelicU_isOpen (q) 1
  refine ⟨D,?_⟩
  intro g hg
  obtain ⟨d,hd,h⟩ := hD g hg
  change 1 * cubicAdelicDiagonal (g*d⁻¹) * (1:CubicFiniteAdeles K)⁻¹ ∈ cubicAdelicU at h
  rw [one_mul,inv_one,mul_one] at h
  exact ⟨d,hd,h⟩

end SelmerRank
end

