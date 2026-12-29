import SelmerRank.HigherPrincipalLift

/-! A generic affine tuple over a characteristic zero field induces an
ambient projective point whose morphism factors through the graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def genericProjectivePoint {ι : Type} (v : ι → K) (hv : v ≠ 0) : Ambient ι where
  asHomogeneousIdeal := Ideal.homogeneousCore _ (RingHom.ker (aeval v).toRingHom)
  isPrime := (RingHom.ker_isPrime (aeval v).toRingHom).homogeneousCore
  not_irrelevant_le := by
    intro h
    apply hv
    funext i
    have hi := h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι ℚ)
      (by decide : 0 < 1) (show X i ∈ homogeneousSubmodule ι ℚ 1 from isHomogeneous_X ℚ i))
    have he := Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (aeval v).toRingHom) hi
    simpa [RingHom.mem_ker] using he

theorem genericProjectivePoint_mem_iff {ι : Type} (v : ι → K) (hv : v ≠ 0)
    {f : MvPolynomial ι ℚ} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ (genericProjectivePoint v hv).asHomogeneousIdeal ↔ aeval v f = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (aeval v).toRingHom) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hf⟩ h⟩

theorem generic_projective_apply (x : Fin n → K) (k : Index n) (hk : affine x k ≠ 0)
    (q : fieldBase K) :
    projectiveValue (affine x) k hk q = genericProjectivePoint (affine x) (fun he => hk (congrFun he k)) := by
  let v := affine x
  have hv : v ≠ 0 := fun he => hk (congrFun he k)
  let p : (Proj.basicOpen (homogeneousSubmodule (Index n) ℚ) (X k)).toScheme :=
    ⟨genericProjectivePoint v hv, by
      change X k ∉ (genericProjectivePoint v hv).asHomogeneousIdeal
      rw [genericProjectivePoint_mem_iff v hv (isHomogeneous_X ℚ k)]
      simpa using hk⟩
  let φ := fractionEval k (aeval ((v k)⁻¹ • v)).toRingHom (by simp [v,hk])
  have he : Spec.map (CommRingCat.ofHom φ) q = (ambientChartIso k).hom p := by
    apply PrimeSpectrum.ext
    ext z
    obtain ⟨d,f,hf,rfl⟩ := HomogeneousLocalization.Away.mk_surjective (homogeneousSubmodule (Index n) ℚ)
      (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      have h := (mem_homogeneousSubmodule _ _).mp hf
      simpa only [Nat.nsmul_eq_mul,mul_one] using h
    rw [fraction_mem_chartPrime k p d f hhom]
    change φ _ ∈ q.asIdeal ↔ f ∈ (genericProjectivePoint v hv).asHomogeneousIdeal
    rw [genericProjectivePoint_mem_iff _ _ hhom]
    have hq : q.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top q.asIdeal with h|h
      · exact h
      · exact (q.isPrime.ne_top h).elim
    rw [hq,Ideal.mem_bot,fractionEval_mk k _ _ _ _ hhom]
    change aeval ((v k)⁻¹ • v) f = 0 ↔ aeval v f = 0
    simp only [aeval_def,← eval_map]
    rw [Graph.eval_scale (hhom.map _)]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hk))
  simp only [projectiveValue,Proj.awayι,Scheme.Hom.comp_apply,he]
  change ((ambientChartIso k).inv ((ambientChartIso k).hom p)).val = _
  rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id]
  rfl

theorem generic_projective_ker (x : Fin n → K) (k : Index n) (hk : affine x k ≠ 0) :
    (embedding n).ker ≤ (projectiveValue (affine x) k hk).ker := by
  let I := Scheme.IdealSheafData.vanishingIdeal (support n)
  change I.subschemeι.ker ≤ _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  have he : (Scheme.IdealSheafData.vanishingIdeal (X := fieldBase K) ⊤) = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  rw [← Scheme.IdealSheafData.map_bot,← he,Scheme.IdealSheafData.map_vanishingIdeal]
  have h : TopologicalSpace.Closeds.closure
      (projectiveValue (affine x) k hk '' (⊤ : TopologicalSpace.Closeds (fieldBase K))) ≤ support n := by
    apply TopologicalSpace.Closeds.closure_le.mpr
    rintro _ ⟨q,_,rfl⟩
    rw [generic_projective_apply]
    change _ ≤ (genericProjectivePoint (affine x) _).asHomogeneousIdeal
    apply Ideal.homogeneousCore_mono
    intro f hf
    change aeval (affine x) f = 0
    rw [← show aeval x (bind₁ (parametrization n) f) = aeval (affine x) f from by
      rw [aeval_bind₁,show (fun i => aeval x (parametrization n i)) = affine x from funext
      (fun i => by simp only [parametrization,affine,segre,directions,Directions.tensor,lines,
        minors,sections,map_prod,map_mul,map_sub,apply_ite (aeval x),aeval_X,map_one])],
      RingHom.mem_ker.mp hf,map_zero]
  exact Scheme.IdealSheafData.gc.monotone_u h


variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]

def normalizedValue (z : Index n → R) (k : Index n) (hk : z k = 1) :
    fieldBase R ⟶ ambient n :=
  Spec.map (CommRingCat.ofHom (fractionEval k (aeval z).toRingHom (by simp [hk]))) ≫
    Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one

omit [IsDomain R] in
theorem normalized_value_generic (φ : R →+* K) (z : Index n → R) (k : Index n) (hk : z k = 1)
    (x : Fin n → K) (l : K) (hz : ∀ j, φ (z j) = l * affine x j)
    (hx : affine x k ≠ 0) :
    Spec.map (CommRingCat.ofHom φ) ≫ normalizedValue z k hk = projectiveValue (affine x) k hx := by
  have h : l = (affine x k)⁻¹ := by
    apply mul_right_cancel₀ hx
    rw [inv_mul_cancel₀ hx,←hz k,hk,map_one]
  rw [normalizedValue,projectiveValue,←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
  have he : φ.comp (aeval (R := ℚ) z).toRingHom =
      (aeval (R := ℚ) ((affine x k)⁻¹ • affine x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_rat
        (φ.comp (aeval (R := ℚ) z).toRingHom |>.comp MvPolynomial.C)
        ((aeval (R := ℚ) ((affine x k)⁻¹ • affine x)).toRingHom.comp MvPolynomial.C)) a
    · intro j
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,
        Pi.smul_apply,smul_eq_mul,←h,hz]
  have hc : φ.comp (fractionEval k (aeval (R := ℚ) z).toRingHom (by simp [hk])) =
      fractionEval k (aeval ((affine x k)⁻¹ • affine x)).toRingHom (by simp [hx]) := by
    ext y
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Index n) ℚ) (pivot_mem _) y
    have hhom : f.IsHomogeneous d := by
      simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
    rw [RingHom.comp_apply,fractionEval_mk _ _ _ _ _ hhom,fractionEval_mk _ _ _ _ _ hhom]
    exact DFunLike.congr_fun he f
  rw [hc]


omit [CharZero K] [IsDomain R] [Algebra ℚ R] in
theorem spec_dominant_injective (φ : R →+* K) (hφ : Function.Injective φ) :
    IsDominant (Spec.map (CommRingCat.ofHom φ)) := by
  apply (isDominant_iff _).mpr
  change DenseRange (PrimeSpectrum.comap φ)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp hφ]
  exact bot_le

theorem normalized_value_lift (φ : R →+* K) (hφ : Function.Injective φ)
    (z : Index n → R) (k : Index n) (hk : z k = 1)
    (x : Fin n → K) (l : K) (hz : ∀ j, φ (z j) = l * affine x j) :
    ∃ f : fieldBase R ⟶ scheme n,
      f ≫ toSpec n = Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) ∧
      ∀ j (hj : affine x j ≠ 0),
        Spec.map (CommRingCat.ofHom φ) ≫ f ≫ embedding n = projectiveValue (affine x) j hj := by
  have hx : affine x k ≠ 0 := by
    intro he
    exact one_ne_zero (show (1 : K) = 0 by rw [←map_one φ,←hk,hz,he,mul_zero])
  have h := normalized_value_generic φ z k hk x l hz hx
  let : IsDominant (Spec.map (CommRingCat.ofHom φ)) := spec_dominant_injective φ hφ
  let : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom φ)) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have hi : (embedding n).ker ≤ (normalizedValue z k hk).ker := by
    have he := generic_projective_ker x k hx
    rw [←h,Scheme.Hom.ker_comp,Scheme.Hom.ker_eq_bot (Spec.map (CommRingCat.ofHom φ)),Scheme.IdealSheafData.map_bot] at he
    exact he
  let : IsClosedImmersion (embedding n) := closedImmersion n
  refine ⟨IsClosedImmersion.lift (embedding n) (normalizedValue z k hk) hi,?_,fun j hj => ?_⟩
  · apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  · rw [IsClosedImmersion.lift_fac,h]
    exact projective_value_eq _ _ _ hx hj


theorem principal_graph_lift [IsLocalRing R] (φ : R →+* K) (hφ : Function.Injective φ)
    (a b : Fin n → R) (hb : ∀ i, φ (b i) ≠ 0)
    (hu : ∀ i, IsUnit (a i) ∨ IsUnit (b i)) (h : principalDirections a b) :
    let x := fun i => φ (a i) / φ (b i)
    affine x ≠ 0 ∧ ∃! f : fieldBase R ⟶ scheme n,
      f ≫ toSpec n = Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) ∧
      ∀ j (hj : affine x j ≠ 0),
        Spec.map (CommRingCat.ofHom φ) ≫ f ≫ embedding n = projectiveValue (affine x) j hj := by
  intro x
  obtain ⟨z,k,l,hk,_,hz⟩ := primitive_segre_exists φ hφ a b hb hu h
  have hx : affine x k ≠ 0 := by
    intro he
    exact one_ne_zero (show (1 : K) = 0 by rw [←map_one φ,←hk,hz,show affine (fun i => φ (a i) / φ (b i)) k = 0 from he,mul_zero])
  obtain ⟨f,hf,hg⟩ := normalized_value_lift φ hφ z k hk x l hz
  refine ⟨fun he => hx (congrFun he k),f,⟨hf,hg⟩,fun g hd => ?_⟩
  let : IsDominant (Spec.map (CommRingCat.ofHom φ)) := spec_dominant_injective φ hφ
  let : IsProper (toSpec n) := proper n
  let : IsClosedImmersion (embedding n) := closedImmersion n
  apply ext_of_isDominant_of_isSeparated (toSpec n) _ (Spec.map (CommRingCat.ofHom φ))
  · rw [←cancel_mono (embedding n),Category.assoc,Category.assoc,hd.2 k hx,hg k hx]
  · exact hd.1.trans hf.symm

end SelmerRank.HigherRecord
