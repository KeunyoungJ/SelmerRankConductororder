import SelmerRank.HigherArchCalibration

/-! Assemble the archimedean derivative in mixed coordinates, counting
complex places twice in the real determinant. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical NumberField
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

abbrev RealPlaces (K : Type) [Field K] := {v : InfinitePlace K // v.IsReal}
abbrev ComplexPlaces (K : Type) [Field K] := {v : InfinitePlace K // v.IsComplex}
abbrev PlaceSpace (K : Type) [Field K] (ι : Type) :=
  (RealPlaces K → ι → ℝ) × (ComplexPlaces K → ι → ℂ)

def placeEquiv (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] :
    (ι → mixedSpace K) ≃L[ℝ] PlaceSpace K ι :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (fun v i => (x i).1 v,fun v i => (x i).2 v)
    invFun := fun x i => (fun v => x.1 v i,fun v => x.2 v i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem place_derivative {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : I → E → E) (x : I → E)
    (L : I → E →L[ℝ] E) (hL : ∀ i, HasStrictFDerivAt (f i) (L i) (x i)) :
    ∃ M : (I → E) →L[ℝ] (I → E), HasStrictFDerivAt (fun y i => f i (y i)) M x ∧
      M.det = ∏ i, (L i).det := by
  let M := ContinuousLinearMap.pi (fun i => (L i).comp (ContinuousLinearMap.proj i))
  refine ⟨M, hasStrictFDerivAt_pi.mpr (fun i => (hL i).comp x (hasStrictFDerivAt_apply i x)), ?_⟩
  exact LinearMap.det_pi (fun i => (L i).toLinearMap)


def mixedMap (f : RealPlaces K → (ι → ℝ) → ι → ℝ)
    (g : ComplexPlaces K → (ι → ℂ) → ι → ℂ) (x : ι → mixedSpace K) : ι → mixedSpace K :=
  (placeEquiv K ι).symm (fun v => f v ((placeEquiv K ι x).1 v),fun v => g v ((placeEquiv K ι x).2 v))

theorem mixed_derivative (f : RealPlaces K → (ι → ℝ) → ι → ℝ)
    (g : ComplexPlaces K → (ι → ℂ) → ι → ℂ) (x : ι → mixedSpace K) (J : ℚ)
    (hf : ∀ v, ∃ L : (ι → ℝ) →L[ℝ] (ι → ℝ),
      HasStrictFDerivAt (f v) L ((placeEquiv K ι x).1 v) ∧ L.det = (J:ℝ))
    (hg : ∀ v, ∃ L : (ι → ℂ) →L[ℂ] (ι → ℂ),
      HasStrictFDerivAt (g v) L ((placeEquiv K ι x).2 v) ∧ L.det = (J:ℂ)) :
    ∃ L : (ι → mixedSpace K) →L[ℝ] (ι → mixedSpace K),
      HasStrictFDerivAt (mixedMap f g) L x ∧ |L.det| = ‖(J:ℝ)‖^Module.finrank ℚ K := by
  let e := placeEquiv K ι
  choose A hA dA using hf
  choose B hB dB using hg
  obtain ⟨M,hM,dM⟩ := place_derivative f (e x).1 A hA
  obtain ⟨N,hN,dN⟩ := place_derivative g (e x).2 (fun v => (B v).restrictScalars ℝ)
    (fun v => (hB v).restrictScalars ℝ)
  refine ⟨_,e.symm.hasStrictFDerivAt.comp x ((HasStrictFDerivAt.prodMap (p := e x) hM hN).comp x e.hasStrictFDerivAt),?_⟩
  change |LinearMap.det (e.symm.toLinearEquiv.toLinearMap ∘ₗ
    (M.toLinearMap.prodMap N.toLinearMap) ∘ₗ e.toLinearEquiv.toLinearMap)| = _
  have hc := LinearMap.det_conj (M.toLinearMap.prodMap N.toLinearMap) e.symm.toLinearEquiv
  refine (congrArg abs hc).trans ?_
  rw [LinearMap.det_prodMap]
  change |M.det * N.det| = _
  rw [dM,dN]
  simp_rw [dA,complexContinuousLinearMap_realDet,dB,Complex.norm_ratCast]
  rw [Finset.prod_const,Finset.prod_const,Finset.card_univ,Finset.card_univ,abs_mul,abs_pow (J:ℝ),
    abs_of_nonneg (pow_nonneg (sq_nonneg |(J:ℝ)|) (Fintype.card (ComplexPlaces K))),←Real.norm_eq_abs,←pow_mul,←pow_add,
    ←card_add_two_mul_card_eq_rank K]

end SelmerRank.HigherSiegel
