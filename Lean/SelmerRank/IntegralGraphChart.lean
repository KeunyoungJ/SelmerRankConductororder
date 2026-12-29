import SelmerRank.GraphFieldHeight

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph Conductor.Diagonal.Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] {ι : Type}

abbrev IntDegreeZero (k : ι) := Away (homogeneousSubmodule ι ℤ) (X k)

theorem intPivot_mem (k : ι) : (X k : MvPolynomial ι ℤ) ∈ homogeneousSubmodule ι ℤ 1 :=
  isHomogeneous_X ℤ k

def integralFractionEval (z : ι → R) (k : ι) (hk : z k = 1) : IntDegreeZero k →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away (X k : MvPolynomial ι ℤ))
    (g := eval₂Hom (Int.castRingHom R) z) (X k) (by rw [eval₂Hom_X',hk]; exact isUnit_one)).comp
      (algebraMap _ (Localization.Away (X k : MvPolynomial ι ℤ)))

theorem integralFractionEval_mk (z : ι → R) (k : ι) (hk : z k = 1)
    (d : ℕ) (f : MvPolynomial ι ℤ) (hf : f.IsHomogeneous d) :
    integralFractionEval z k hk (Away.mk _ (intPivot_mem k) d f (by simpa using hf)) =
      eval₂Hom (Int.castRingHom R) z f := by
  simp only [integralFractionEval,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp [hk]

def integralProjectiveMap (z : ι → R) (k : ι) (hk : z k = 1) :
    fieldBase R ⟶ Proj (homogeneousSubmodule ι ℤ) :=
  Spec.map (CommRingCat.ofHom (integralFractionEval z k hk)) ≫
    Proj.awayι _ (X k) (intPivot_mem k) Nat.zero_lt_one

theorem integralProjectiveMap_mem (z : ι → R) (k : ι) (hk : z k = 1)
    (p : PrimeSpectrum R) {f : MvPolynomial ι ℤ} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ (integralProjectiveMap z k hk p).asHomogeneousIdeal ↔
      eval₂Hom (Int.castRingHom R) z f ∈ p.asIdeal := by
  let U := Proj.basicOpen (homogeneousSubmodule ι ℤ) (X k)
  let e := Proj.basicOpenIsoSpec _ _ (intPivot_mem k) Nat.zero_lt_one
  let q : PrimeSpectrum (IntDegreeZero k) := Spec.map (CommRingCat.ofHom (integralFractionEval z k hk)) p
  let y : U.toScheme := e.inv q
  have hy : e.hom y = q := by
    change (e.inv ≫ e.hom) q = q
    rw [Iso.inv_hom_id]
    rfl
  have he : integralProjectiveMap z k hk p = y.val := rfl
  have hm : Away.mk _ (intPivot_mem k) d f (by simpa using hf) ∈ (e.hom y).asIdeal ↔
      f ∈ y.val.asHomogeneousIdeal := by
    dsimp [e]
    rw [Proj.basicOpenIsoSpec_hom]
    exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply _ y _
  rw [hy] at hm
  rw [he,← hm]
  change integralFractionEval z k hk _ ∈ p.asIdeal ↔ _
  rw [integralFractionEval_mk z k hk _ _ hf]

theorem integralProjectiveMap_over (z : ι → R) (k : ι) (hk : z k = 1) :
    integralProjectiveMap z k hk ≫ Proj.toSpecZero _ ≫
      Spec.map (integerConstants ι).toCommRingCatIso.hom =
      Spec.map (CommRingCat.ofHom (Int.castRingHom R)) := by
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_int _ _)

theorem integralFractionEval_map {S : Type} [CommRing S] (g : R →+* S)
    (z : ι → R) (k : ι) (hk : z k = 1) :
    g.comp (integralFractionEval z k hk) =
      integralFractionEval (g ∘ z) k (by simp [hk]) := by
  ext1 a
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (intPivot_mem k) a
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [RingHom.comp_apply,integralFractionEval_mk _ _ _ _ _ hhom,integralFractionEval_mk _ _ _ _ _ hhom,
    eval₂Hom,eval₂Hom]
  change g (eval₂ (Int.castRingHom R) z f) = eval₂ (Int.castRingHom S) (g ∘ z) f
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {K : Type} [Field K] [NumberField K]

def generalFractionEval (z : ι → K) (p : MvPolynomial ι ℚ) (hp : aeval z p = 1) :
    Away (homogeneousSubmodule ι ℚ) p →+* K :=
  (IsLocalization.Away.lift (S := Localization.Away p) (g := (aeval z).toRingHom)
    p (hp ▸ isUnit_one)).comp (algebraMap _ (Localization.Away p))

theorem generalFractionEval_mk (z : ι → K) (p : MvPolynomial ι ℚ) (hp : aeval z p = 1)
    (hm : p ∈ homogeneousSubmodule ι ℚ 1)
    (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    generalFractionEval z p hp (Away.mk _ hm d f (by simpa using hf)) = aeval z f := by
  simp only [generalFractionEval,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp [hp]

theorem integralFractionEval_generic (z : ι → K) (k : ι) (hk : z k = 1) :
    (generalFractionEval z ((coeffGraded (Int.castRingHom ℚ)) (X k))
      (by change aeval z (MvPolynomial.map _ (X k)) = 1; simp [hk])).comp
      (Away.map (coeffGraded (Int.castRingHom ℚ)) (X k)) = integralFractionEval z k hk := by
  ext1 a
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (intPivot_mem k) a
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [RingHom.comp_apply,Away.map_mk,integralFractionEval_mk _ _ _ _ _ hhom]
  have hmap : ((coeffGraded (Int.castRingHom ℚ)) f).IsHomogeneous d := hhom.map _
  rw [generalFractionEval_mk _ _ _ _ _ _ hmap]
  change aeval z (MvPolynomial.map (Int.castRingHom ℚ) f) = _
  simp only [aeval_def,eval₂_map,eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

variable {n : ℕ}

theorem fieldAmbientMap_integral (x : Fin n → K) (k : Index n) (hk : affine x k ≠ 0) :
    fieldAmbientMap x k hk ≫ ambientGeneric n =
      integralProjectiveMap ((affine x k)⁻¹ • affine x) k (by simp [hk]) := by
  let z := (affine x k)⁻¹ • affine x
  have hz : z k = 1 := by simp [z,hk]
  have he (p : MvPolynomial (Index n) ℚ) (hp : p = X k) (h1 : aeval z p = 1)
      (hm : p ∈ homogeneousSubmodule (Index n) ℚ 1) :
      fieldAmbientMap x k hk = Spec.map (CommRingCat.ofHom (generalFractionEval z p h1)) ≫
        Proj.awayι _ p hm Nat.zero_lt_one := by
    subst p
    rfl
  rw [he ((coeffGraded (Int.castRingHom ℚ)) (X k))
    (MvPolynomial.map_X _ _) (by change aeval z (MvPolynomial.map _ (X k)) = 1; simp [hz])
    ((coeffGraded (Int.castRingHom ℚ)).2 (intPivot_mem k))]
  unfold ambientGeneric
  rw [Category.assoc,Proj.awayι_comp_map,← Category.assoc,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,integralFractionEval_generic]
  rfl

end SelmerRank
