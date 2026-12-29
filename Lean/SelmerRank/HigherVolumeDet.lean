import SelmerRank.HigherAtlasLocalVolume
import SelmerRank.HigherGraphPrincipal

/-! Comparing two local generators of the top exterior power after
evaluation against a determinant on the function field. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry Algebra Module KaehlerDifferential CategoryTheory
open scoped Classical TensorProduct
namespace SelmerRank.HigherRecord
open Conductor.Diagonal
variable {n : ℕ} {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem alternating_basis_value (e : Basis (Fin n) R M) (f : M [⋀^Fin n]→ₗ[R] N)
    (v : Fin n → M) : f v = e.det v • f e := by
  let g := (LinearMap.toSpanSingleton R N (f e)).compAlternatingMap e.det
  have h : f = g := by
    refine Basis.ext_alternating e fun i hi => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change f (e ∘ σ) = g (e ∘ σ)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm]
    have hg : g e = f e := by
      simp [g,Basis.det_self]
    rw [hg]
  exact DFunLike.congr_fun h v

theorem alternating_basis_unit (e d : Basis (Fin n) R M) (f : M [⋀^Fin n]→ₗ[R] N) :
    ∃ u : Rˣ, f d = u.val • f e := by
  obtain ⟨u,hu⟩ := e.isUnit_det d
  exact ⟨u,by rw [hu,alternating_basis_value e]⟩


theorem exterior_basis_value {F : Type} [Field F] [Algebra R F]
    {D : Type} [AddCommGroup D] [Module F D] [Module R D] [IsScalarTower R F D]
    (g : M →ₗ[R] D) (f : ⋀[F]^n D →ₗ[F] F)
    (e : Basis (Fin n) R M) (v : Fin n → M) :
    f (exteriorPower.ιMulti F n (fun i => g (v i))) =
      algebraMap R F (e.det v) * f (exteriorPower.ιMulti F n (fun i => g (e i))) := by
  let h := f.compAlternatingMap (exteriorPower.ιMulti F n)
  let h' : D [⋀^Fin n]→ₗ[R] F :=
    ⟨h.toMultilinearMap.restrictScalars R,h.map_eq_zero_of_eq'⟩
  let a := h'.compLinearMap g
  have he := alternating_basis_value e a v
  rw [Algebra.smul_def] at he
  exact he


theorem determinant_local_formula {F : Type} [Field F] [Algebra R F]
    {D : Type} [AddCommGroup D] [Module F D] [Module R D] [IsScalarTower R F D]
    (g : M →ₗ[R] D) (f : ⋀[F]^n D →ₗ[F] F) (ω : ⋀[F]^n D) (hω : f ω = 1)
    (e d : Basis (Fin n) R M) (a : R) (u : Rˣ) (b : F)
    (h : (algebraMap R F a * b * algebraMap R F u.val) • ω =
      exteriorPower.ιMulti F n (fun i => g (e i))) :
    ∃ v : Rˣ, f (exteriorPower.ιMulti F n (fun i => g (d i))) =
      algebraMap R F (a * v.val) * b := by
  obtain ⟨v,hv⟩ := e.isUnit_det d
  refine ⟨v * u,?_⟩
  rw [exterior_basis_value g f e,←h,map_smul,hω,smul_eq_mul,mul_one,Units.val_mul,
    map_mul,map_mul,hv]
  ring


variable {W : Scheme.{0}} [IsIntegral W] {F : Type} [Field F] [Algebra ℚ F]
    {I : Type} (A : CartierAtlas W F I n)

theorem atlas_log_determinant (frame : I → F) (B : W.IdealSheafData)
    (h : A.IsLogCanonical frame B) (k : I) :
    ∃ ψ : ⋀[F]^n Ω[F⁄ℚ] →ₗ[F] F, ∀ (i : I) (y : A.Patch i),
      let S := W.presheaf.stalk (A.incl i y)
      let := (atlasStalkHom A i y).toAlgebra
      let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
      let := (atlasStalkField A k i y).toAlgebra
      let := @IsScalarTower.of_algebraMap_eq' ℚ S F _ _ _ _ (atlasStalkField A k i y).toAlgebra
        _ (RingHom.ext_rat _ _)
      ∃ f : A.RingAt i, A.IsEquation B i f ∧
        ∀ d : Basis (Fin n) S Ω[S⁄ℚ], ∃ u : Sˣ,
          ψ (exteriorPower.ιMulti F n (fun a => KaehlerDifferential.map ℚ ℚ S F (d a))) =
            atlasStalkField A k i y (atlasStalkHom A i y f * u.val) * frame i := by
  obtain ⟨ω,hω,hvol⟩ := atlas_stalk_log_volume A frame B h k
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one F hω
  refine ⟨ψ,fun i y => ?_⟩
  let S := W.presheaf.stalk (A.incl i y)
  let : Algebra ℚ S := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
  let : Algebra S F := (atlasStalkField A k i y).toAlgebra
  let : IsScalarTower ℚ S F := @IsScalarTower.of_algebraMap_eq' ℚ S F _ _ _ _
    (atlasStalkField A k i y).toAlgebra _ (RingHom.ext_rat _ _)
  obtain ⟨f,u,e,hf,he⟩ := hvol i y
  refine ⟨f,hf,fun d => ?_⟩
  exact determinant_local_formula (KaehlerDifferential.map ℚ ℚ S F) ψ ω hψ e d
    (atlasStalkHom A i y f) u (frame i) he


omit [Algebra ℚ F] in
theorem atlas_stalk_equation (B : W.IdealSheafData) (i : I) (y : A.Patch i)
    (f : A.RingAt i) (hf : A.IsEquation B i f) :
    stalkIdeal B (A.incl i y) = Ideal.span {atlasStalkHom A i y f} ∧
      atlasStalkHom A i y f ≠ 0 := by
  let : IsOpenImmersion (A.incl i) := A.immersion i
  let : IsIso ((A.incl i).stalkMap y) := inferInstance
  let U : (A.Patch i).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let r := (A.Patch i).presheaf.germ U.1 y trivial
  let t := (Scheme.ΓSpecIso (CommRingCat.of (A.RingAt i))).inv
  have h : (B.comap (A.incl i)).ideal U = Ideal.span {t.hom f} := hf.1
  have he : stalkIdeal (B.comap (A.incl i)) y = Ideal.span {r.hom (t.hom f)} := by
    rw [stalk_ideal_open _ U y trivial,h,Ideal.map_span,Set.image_singleton]
  rw [stalk_ideal_pullback] at he
  have e := congrArg (Ideal.map (inv ((A.incl i).stalkMap y)).hom) he
  rw [Ideal.map_map,←CommRingCat.hom_comp,IsIso.hom_inv_id,Ideal.map_span,Set.image_singleton] at e
  refine ⟨(Ideal.map_id _).symm.trans e,?_⟩
  let : IsDomain (A.RingAt i) := Function.Injective.isDomain _ (A.injective i)
  let : Nontrivial Γ(A.Patch i, ⊤) := (ConcreteCategory.bijective_of_isIso t).1.nontrivial
  have hne : f ≠ 0 := by
    intro h'
    have hs : t.hom f ∈ nonZeroDivisors _ := hf.2
    rw [h',map_zero] at hs
    exact nonZeroDivisors.ne_zero hs rfl
  intro h0
  apply (map_ne_zero_iff _ (A.injective i)).mpr hne
  rw [←atlas_stalk_hom A i i y,RingHom.comp_apply,h0,map_zero]


theorem atlas_determinant_generator (frame : I → F) (B : W.IdealSheafData)
    (h : A.IsLogCanonical frame B) (k : I) :
    ∃ ψ : ⋀[F]^n Ω[F⁄ℚ] →ₗ[F] F, ∀ (i : I) (y : A.Patch i),
      let S := W.presheaf.stalk (A.incl i y)
      let := (atlasStalkHom A i y).toAlgebra
      let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
      let := (atlasStalkField A k i y).toAlgebra
      let := @IsScalarTower.of_algebraMap_eq' ℚ S F _ _ _ _ (atlasStalkField A k i y).toAlgebra
        _ (RingHom.ext_rat _ _)
      ∀ (a : S) (d : Basis (Fin n) S Ω[S⁄ℚ]),
        stalkIdeal B (A.incl i y) = Ideal.span {a} → a ≠ 0 ∧ ∃ u : Sˣ,
          ψ (exteriorPower.ιMulti F n (fun j => KaehlerDifferential.map ℚ ℚ S F (d j))) =
            atlasStalkField A k i y (a * u.val) * frame i := by
  obtain ⟨ψ,hψ⟩ := atlas_log_determinant A frame B h k
  refine ⟨ψ,fun i y a d ha => ?_⟩
  obtain ⟨f,hf,he⟩ := hψ i y
  obtain ⟨hb,hne⟩ := atlas_stalk_equation A B i y f hf
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (ha.symm.trans hb)
  obtain ⟨v,hv⟩ := he d
  refine ⟨fun hz => hne (by rw [←hu,hz,zero_mul]),u*v,?_⟩
  rw [hv,←hu,Units.val_mul,mul_assoc]

end SelmerRank.HigherRecord
