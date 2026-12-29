import SelmerRank.HigherDiagonalLog

/-! A projective system on the atlas gives a morphism. Compatibility
on overlaps is checked at the common generic point. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {W : Scheme.{0}} {K : Type} [Field K] {I : Type} {n : ℕ}
  (A : CartierAtlas W K I n)

def atlasCover : W.OpenCover where
  I₀ := I
  X := A.Patch
  f := A.incl
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨A.cover,A.immersion⟩

theorem atlas_overlap_dominant (i j : I) : IsDominant (A.genericOverlap i j) := by
  let : IsOpenImmersion (A.incl j) := A.immersion j
  let f := pullback.fst (A.incl i) (A.incl j)
  have : IsOpenImmersion f := by unfold f; infer_instance
  have : IsDominant (A.genericOverlap i j ≫ f) := by
    unfold f CartierAtlas.genericOverlap CartierAtlas.generic
    rw [pullback.lift_fst]
    exact A.generic_dominant i
  exact IsDominant.of_comp_of_isOpenImmersion _ f

theorem atlas_glue {Y S : Scheme.{0}} (π : W ⟶ S) (q : Y ⟶ S) [IsSeparated q]
    (f : ∀ i, A.Patch i ⟶ Y) (hf : ∀ i, f i ≫ q = A.incl i ≫ π)
    (hg : ∀ i j, A.generic i ≫ f i = A.generic j ≫ f j) :
    ∃! g : W ⟶ Y, ∀ i, A.incl i ≫ g = f i := by
  let U := atlasCover A
  have hc (i j : I) : pullback.fst (A.incl i) (A.incl j) ≫ f i =
      pullback.snd (A.incl i) (A.incl j) ≫ f j := by
    let : IsOpenImmersion (A.incl j) := A.immersion j
    let : IsDomain (A.RingAt i) := Function.Injective.isDomain _ (A.injective i)
    let : IsReduced (A.Overlap i j) := isReduced_of_isOpenImmersion (pullback.fst _ _)
    let : IsDominant (A.genericOverlap i j) := atlas_overlap_dominant A i j
    apply ext_of_isDominant_of_isSeparated q _ (A.genericOverlap i j)
    · rw [←Category.assoc,←Category.assoc]
      change (_ ≫ pullback.fst (A.incl i) (A.incl j)) ≫ _ =
        (_ ≫ pullback.snd (A.incl i) (A.incl j)) ≫ _
      unfold CartierAtlas.genericOverlap CartierAtlas.generic
      rw [pullback.lift_fst,pullback.lift_snd]
      exact hg i j
    · rw [Category.assoc,Category.assoc,hf,hf,←Category.assoc,←Category.assoc]
      exact congrArg (· ≫ π) pullback.condition
  refine ⟨U.glueMorphisms f hc,fun i => U.ι_glueMorphisms f hc i,fun g h => ?_⟩
  exact U.hom_ext _ _ (fun i => (h i).trans (U.ι_glueMorphisms f hc i).symm)


variable [Algebra ℚ K]

def atlasFraction {ι : Type} (v : ι → K) (p : MvPolynomial ι ℚ)
    (hp : aeval v p ≠ 0) : Away (homogeneousSubmodule ι ℚ) p →+* K :=
  (IsLocalization.Away.lift (S := Localization.Away p) p (g := (aeval v).toRingHom)
    (isUnit_iff_ne_zero.mpr hp)).comp (algebraMap _ (Localization.Away p))

theorem atlasFraction_mk {ι : Type} (v : ι → K) (k : ι) (hk : v k ≠ 0)
    (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    atlasFraction v (X k) (by simpa using hk)
      (Away.mk _ (pivot_mem k) d f (by simpa using hf)) = aeval v f / v k ^ d := by
  simp only [atlasFraction,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp only [map_pow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X]
  field_simp

theorem atlas_normalized_eq {ι : Type} (v : ι → K) (k : ι) (hk : v k ≠ 0) :
    fractionEval k (aeval ((v k)⁻¹ • v)).toRingHom (by simp [hk]) =
      atlasFraction v (X k) (by simpa using hk) := by
  ext1 z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [fractionEval_mk _ _ _ _ _ hhom,atlasFraction_mk v k hk _ _ hhom]
  change aeval ((v k)⁻¹ • v) f = _
  simp only [aeval_def,← eval_map]
  rw [Graph.eval_scale (hhom.map _),inv_pow,div_eq_mul_inv,mul_comm]

theorem atlasFraction_comp {ι : Type} (v : ι → K) (k l : ι)
    (hk : v k ≠ 0) (p : MvPolynomial ι ℚ) (he : p = X k * X l)
    (hp : aeval v p ≠ 0) :
    (atlasFraction v p hp).comp (awayMap _ (pivot_mem l) he) =
      atlasFraction v (X k) (by simpa using hk) := by
  ext1 z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [RingHom.comp_apply,awayMap_mk,atlasFraction_mk v k hk _ _ hhom]
  simp only [atlasFraction,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,he,map_pow,map_mul,aeval_X,mul_pow]
  field_simp

theorem atlas_projective_glue {C : Type} (v : C → K) (k l : C) (hk : v k ≠ 0)
    (hl : v l ≠ 0) :
    Spec.map (CommRingCat.ofHom (fractionEval k (aeval ((v k)⁻¹ • v)).toRingHom (by simp [hk]))) ≫
      Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one =
    Spec.map (CommRingCat.ofHom (fractionEval l (aeval ((v l)⁻¹ • v)).toRingHom (by simp [hl]))) ≫
      Proj.awayι _ (X l) (pivot_mem l) Nat.zero_lt_one := by
  have hp : aeval v (X k * X l : MvPolynomial C ℚ) ≠ 0 := by simp [hk,hl]
  rw [atlas_normalized_eq v k hk,atlas_normalized_eq v l hl,
    ← atlasFraction_comp v k l hk _ rfl hp,
    ← atlasFraction_comp v l k hl _ (mul_comm _ _) hp,
    CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]


variable {C : Type} (L : A.System C)

def projectivePatch (i : I) : A.Patch i ⟶ Proj (homogeneousSubmodule C ℚ) :=
  Spec.map (CommRingCat.ofHom (fractionEval (L.pivot i) (aeval (R := ℚ) (L.entry i)).toRingHom
    (by simp))) ≫ Proj.awayι _ (X (L.pivot i)) (pivot_mem _) Nat.zero_lt_one

theorem projective_generic (i : I) :
    A.generic i ≫ projectivePatch A L i =
      Spec.map (CommRingCat.ofHom (fractionEval (L.pivot i)
        (aeval (R := ℚ) ((L.sectionValue (L.pivot i))⁻¹ • L.sectionValue)).toRingHom
        (by simp [L.ne i]))) ≫ Proj.awayι _ (X (L.pivot i)) (pivot_mem _) Nat.zero_lt_one := by
  rw [projectivePatch,CartierAtlas.generic,←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
  have h : (A.ρ i).comp (aeval (R := ℚ) (L.entry i)).toRingHom =
      (aeval (R := ℚ) ((L.sectionValue (L.pivot i))⁻¹ • L.sectionValue)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_rat
        (((A.ρ i).comp (aeval (R := ℚ) (L.entry i)).toRingHom).comp MvPolynomial.C)
        ((aeval (R := ℚ) ((L.sectionValue (L.pivot i))⁻¹ • L.sectionValue)).toRingHom.comp MvPolynomial.C)) a
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,
        L.ratio,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have he : (A.ρ i).comp (fractionEval (L.pivot i) (aeval (R := ℚ) (L.entry i)).toRingHom
      (by simp)) = fractionEval (L.pivot i) (aeval ((L.sectionValue (L.pivot i))⁻¹ •
        L.sectionValue)).toRingHom (by simp [L.ne i]) := by
    ext z
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule C ℚ) (pivot_mem _) z
    have hhom : f.IsHomogeneous d := by
      have ht := (mem_homogeneousSubmodule _ _).mp hf
      simpa only [Nat.nsmul_eq_mul,mul_one] using ht
    rw [RingHom.comp_apply,fractionEval_mk _ _ _ _ _ hhom,fractionEval_mk _ _ _ _ _ hhom]
    exact DFunLike.congr_fun h f
  rw [he]


theorem atlas_projective [Finite C] (π : W ⟶ rationalBase) :
    ∃! g : W ⟶ Proj (homogeneousSubmodule C ℚ), ∀ i, A.incl i ≫ g = projectivePatch A L i := by
  let : IsProper (projection C) := projection_proper C
  apply atlas_glue A π (projection C)
  · intro i
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  · intro i j
    rw [projective_generic,projective_generic]
    exact atlas_projective_glue _ _ _ (L.ne i) (L.ne j)

def coordinateMap (n : ℕ) [NeZero n] (a : Fin n) :
    scheme n ⟶ Proj (homogeneousSubmodule Bool ℚ) :=
  (atlas_projective (atlas n) (factorSystem (.inl a)) (toSpec n)).exists.choose

theorem coordinate_map_chart (n : ℕ) [NeZero n] (a : Fin n) (i : SchemeChartIndex n) :
    chartMap i ≫ coordinateMap n a = projectivePatch (atlas n) (factorSystem (.inl a)) i :=
  (atlas_projective (atlas n) (factorSystem (.inl a)) (toSpec n)).exists.choose_spec i

theorem coordinate_map_over (n : ℕ) [NeZero n] (a : Fin n) :
    coordinateMap n a ≫ projection Bool = toSpec n := by
  apply (atlasCover (atlas n)).hom_ext
  intro (i : SchemeChartIndex n)
  rw [←Category.assoc]
  change (chartMap i ≫ coordinateMap n a) ≫ projection Bool = chartMap i ≫ toSpec n
  rw [coordinate_map_chart]
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

end SelmerRank.HigherRecord
