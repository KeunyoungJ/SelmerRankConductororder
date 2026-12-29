import SelmerRank.HigherWeilDisintegration

/-! Local sections through any point where the normalized invariant
Jacobian admits a right inverse. The inverse is strictly differentiable
on a neighborhood over an arbitrary complete valued field. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
noncomputable section
open NumberField Matrix Filter Set Topology
open scoped Classical NumberField Topology

namespace SelmerRank.HigherWeilSubmersion
open HigherWeilInvariantJet HigherWeilNormalized HigherWeilLocalIntegral HigherWeilDisintegration

section Inverse
variable {F E : Type} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
    [CompleteSpace E]

theorem local_inverse (f : E → E) (a : E)
    (hf : ∀ᶠ x in 𝓝 a, ∃ A : E ≃L[F] E, HasStrictFDerivAt f (A : E →L[F] E) x) :
    ∃ g : E → E, g (f a) = a ∧
      ∀ᶠ y in 𝓝 (f a), (∀ᶠ z in 𝓝 y, f (g z) = z) ∧
        ∃ L : E →L[F] E, HasStrictFDerivAt g L y := by
  obtain ⟨A,hA⟩ := hf.self_of_nhds
  let g := hA.localInverse f A a
  refine ⟨g,hA.localInverse_apply_image,?_⟩
  have hl : ∀ᶠ x in 𝓝 a, ∀ᶠ z in 𝓝 x, g (f z) = z :=
    eventually_eventually_nhds.mpr hA.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (f a), ∀ᶠ z in 𝓝 y, f (g z) = z :=
    eventually_eventually_nhds.mpr hA.eventually_right_inverse
  filter_upwards [hr,hA.localInverse_tendsto.eventually (hf.and hl)] with y hy h
  obtain ⟨⟨B,hB⟩,hC⟩ := h
  refine ⟨hy,B.symm.toContinuousLinearMap,?_⟩
  have he : HasStrictFDerivAt g B.symm.toContinuousLinearMap (f (g y)) :=
    hB.to_local_left_inverse hC
  rwa [hy.self_of_nhds] at he

end Inverse

section Matrix
variable {F : Type} [NontriviallyNormedField F] {d n e : ℕ}

theorem jac_continuous {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (a b : F) :
    Continuous (jac I a b) := by
  unfold jac
  apply continuous_const.matrix_mul
  apply continuous_matrix
  intro i j
  exact MvPolynomial.continuous_eval _

theorem restrict_derivative [CompleteSpace F]
    (p : (Fin d → F) → Fin 2 → F) (J : (Fin d → F) → Matrix (Fin 2) (Fin d) F)
    (hJ : ∀ x, ∃ L : (Fin d → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt p L x ∧ ∀ u, L u = J x *ᵥ u)
    (s : (Fin 2 → F) → Fin d → F) (U : Matrix (Fin d) (Fin 2) F)
    (hs : ∀ z, HasStrictFDerivAt s U.mulVecLin.toContinuousLinearMap z)
    (y : Fin 2 → F) (hy : (J (s y) * U).det ≠ 0) :
    ∃ A : (Fin 2 → F) ≃L[F] (Fin 2 → F),
      HasStrictFDerivAt (p ∘ s) (A : (Fin 2 → F) →L[F] (Fin 2 → F)) y := by
  obtain ⟨L,hL,he⟩ := hJ (s y)
  let H := L.comp U.mulVecLin.toContinuousLinearMap
  have hu : IsUnit (LinearMap.det H.toLinearMap) := by
    have hM : H.toLinearMap.toMatrix' = J (s y) * U := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [LinearMap.toMatrix'_mulVec,←mulVec_mulVec,←he]
      rfl
    rw [←LinearMap.det_toMatrix',hM]
    exact isUnit_iff_ne_zero.mpr hy
  let A := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have hA : A.toContinuousLinearMap = H :=
    ContinuousLinearMap.ext fun u => LinearMap.equivOfIsUnitDet_apply hu u
  exact ⟨A,hA.symm ▸ (show HasStrictFDerivAt (p ∘ s) H y from hL.comp y (hs y))⟩

end Matrix

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "Z" => Fin 2 → F
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

theorem through {d : ℕ} (p : (Fin d → F) → (Z))
    (J : (Fin d → F) → Matrix (Fin 2) (Fin d) F) (hC : Continuous J)
    (hJ : ∀ x, ∃ L : (Fin d → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt p L x ∧ ∀ u, L u = J x *ᵥ u)
    (S : Set (Fin d → F)) (ho : IsOpen S)
    (hr : ∀ x ∈ S, ∃ U : Matrix (Fin d) (Fin 2) F, J x * U = 1) : Through v p S := by
  intro x hx
  obtain ⟨U,hU⟩ := hr x hx
  let s := fun z => x + U.mulVecLin.toContinuousLinearMap z
  have hs (z) : HasStrictFDerivAt s U.mulVecLin.toContinuousLinearMap z :=
    U.mulVecLin.toContinuousLinearMap.hasStrictFDerivAt.const_add x
  have he : s 0 = x := by simp [s]
  have hdet : Continuous (fun y => (J (s y) * U).det) :=
    ((hC.comp (continuous_iff_continuousAt.mpr (fun y => (hs y).continuousAt))).matrix_mul
      continuous_const).matrix_det
  have hne := hdet.continuousAt.eventually_ne
    (show (J (s 0) * U).det ≠ 0 by rw [he,hU,det_one]; exact one_ne_zero)
  obtain ⟨g,hg,hg'⟩ := local_inverse («F»:=F) (p ∘ s) 0
    (hne.mono (fun y hy => restrict_derivative p J hJ s U hs y hy))
  rw [Function.comp_apply,he] at hg hg'
  have hx' : (s ∘ g) (p x) = x := by rw [Function.comp_apply,hg,he]
  have hc := (hs (g (p x))).continuousAt.comp hg'.self_of_nhds.2.choose_spec.continuousAt
  refine ⟨s ∘ g,hx',?_⟩
  filter_upwards [hg',hc.eventually (ho.mem_nhds (hx'.symm ▸ hx))] with z hz hsz
  exact ⟨hsz,hz.1,_,(hs _).comp z hz.2.choose_spec⟩

theorem through_four (S : Set (Fin 20 → F)) (ho : IsOpen S)
    (hr : ∀ x ∈ S, ∃ U, QuadricWeilCalibration.jac x * U = (1 : Matrix (Fin 2) (Fin 2) F)) :
    Through v invFour S :=
  through v invFour QuadricWeilCalibration.jac
    (jac_continuous quadricDeltaStarInvariantPair 331776 191102976)
    (strict quadricDeltaStarInvariantPair 331776 191102976) S ho hr

theorem through_five (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (S : Set (Fin 50 → F)) (ho : IsOpen S)
    (hr : ∀ x ∈ S, ∃ U, PfaffianWeilCalibration.jac hD N₀ x * U = (1 : Matrix (Fin 2) (Fin 2) F)) :
    Through v (invFive hD N₀) S :=
  through v (invFive hD N₀) (PfaffianWeilCalibration.jac hD N₀)
    (jac_continuous (pfaffianActualInvariantPair hD N₀) 1296 46656)
    (strict (pfaffianActualInvariantPair hD N₀) 1296 46656) S ho hr

end SelmerRank.HigherWeilSubmersion
