import SelmerRank.CubicRayNorm
import SelmerRank.CubicPermutation
import SelmerRank.CompletionExtensionFinite

/-! The kernel condition on decomposition groups implies trivial
ramification index above three, also after the intermediate base change. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank.CubicThreeUnramified
open CubicPermutation
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K

section Local
variable {M : Type} [Field M] [Algebra K M] [CharZero M]
local notation "Λ" => AlgebraicClosure M

theorem in_base (ρ : Γ →* S₃) [Normal K (L ρ)] (i : Ω →ₐ[K] Λ)
    (hk : ∀ σ : GaloisAut M, ρ (restriction i σ) = 1)
    (j : L ρ →ₐ[K] Λ) (x : L ρ) : j x ∈ Set.range (algebraMap M Λ) := by
  let g : L ρ →ₐ[K] Λ := i.comp (L ρ).val
  have hx : ((minpoly K x).map (algebraMap K (L ρ))).IsRoot x := by
    rw [Polynomial.IsRoot.def,Polynomial.eval_map]
    exact minpoly.aeval K x
  have hs := (inferInstance : Normal K (L ρ)).splits x
  have he : ((minpoly K x).map (algebraMap K (L ρ))).map g.toRingHom =
      ((minpoly K x).map (algebraMap K (L ρ))).map j.toRingHom := by
    rw [Polynomial.map_map,Polynomial.map_map]
    congr 1
    ext r
    exact (g.commutes r).trans (j.commutes r).symm
  have hr := hx.map j.toRingHom
  rw [←he] at hr
  obtain ⟨y,hy⟩ := hs.mem_range_of_isRoot ((minpoly.monic
    (Algebra.IsIntegral.isIntegral (R:=K) x)).map _).ne_zero hr
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=M) _).mpr
  intro σ
  change i (y:Ω) = j x at hy
  rw [←hy]
  rw [←restriction_commutes,L_fixed ρ y _ (hk σ)]

end Local

section Prime
variable [NumberField K] {T : Type} [Field T] [NumberField T] [Algebra K T]
variable (v : FinitePrime K) (w : FinitePrime T) [w.asIdeal.LiesOver v.asIdeal]

theorem local_lift (hk : ∀ j : T →ₐ[K] AlgebraicClosure (LocalField v),
    ∀ x : T, j x ∈ Set.range (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))))
    (x : T) : ∃ y : LocalField v, finiteCompletionMap v w y = algebraMap T (LocalField w) x := by
  let := finiteCompletionAlgebra v w
  let : IsScalarTower K (LocalField v) (LocalField w) := finiteCompletionTower v w
  let : Module.Finite (LocalField v) (LocalField w) := finiteCompletionFinite v w
  let j : LocalField w →ₐ[LocalField v] AlgebraicClosure (LocalField v) := IsAlgClosed.lift
  let g := (j.restrictScalars K).comp (IsScalarTower.toAlgHom K T (LocalField w))
  obtain ⟨y,hy⟩ := hk g x
  exact ⟨y,j.injective ((j.commutes y).trans hy)⟩

theorem approximation (x : T) (hx : x ≠ 0) (y : LocalField v)
    (hy : finiteCompletionMap v w y = algebraMap T (LocalField w) x) :
    ∃ z : K, w.valuation T (algebraMap K T z) = w.valuation T x := by
  let a := algebraMap T (LocalField w) x
  have hn : (localValuation w).restrict a ≠ 0 :=
    ((localValuation w).restrict.ne_zero_iff).mpr ((map_ne_zero_iff _ (algebraMap T _).injective).mpr hx)
  have ho := (Valued.isOpen_sphere (LocalField w) hn).preimage (finiteCompletionMap_continuous v w)
  obtain ⟨z,hz⟩ := (v.denseRange_algebraMap K).exists_mem_open ho ⟨y,by
    change (localValuation w).restrict (finiteCompletionMap v w y) = _
    rw [hy]⟩
  refine ⟨z,?_⟩
  change (localValuation w).restrict (finiteCompletionMap v w (algebraMap K (LocalField v) z)) =
    (localValuation w).restrict (algebraMap T (LocalField w) x) at hz
  rwa [finiteCompletionMap_algebraMap,Valuation.restrict_inj,
    localValuation_algebraMap,localValuation_algebraMap] at hz



theorem unramified (hk : ∀ j : T →ₐ[K] AlgebraicClosure (LocalField v),
    ∀ x : T, j x ∈ Set.range (algebraMap (LocalField v) (AlgebraicClosure (LocalField v)))) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨x,hx⟩ := w.valuation_exists_uniformizer T
  have hx' : x ≠ 0 := by
    intro he
    rw [he,map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  obtain ⟨y,hy⟩ := local_lift v w hk x
  obtain ⟨z,hz⟩ := approximation v w x hx' y hy
  rw [←valuation_liesOver T v,hx] at hz
  have hz' : z ≠ 0 := by
    intro he
    rw [he,map_zero,zero_pow (Ideal.ramificationIdx_pos_of_isDedekindDomain'
      w.asIdeal v.ne_bot).ne'] at hz
    exact WithZero.exp_ne_zero hz.symm
  rw [valuation_eq_exp_coeffOrder v hz',←WithZero.exp_nsmul,WithZero.exp_injective.eq_iff,
    Int.nsmul_eq_mul,mul_neg,neg_inj] at hz
  exact Nat.eq_one_of_dvd_one (by
    have h := congrArg Int.natAbs hz
    simpa using (show (w.asIdeal.ramificationIdx (𝓞 K) : ℤ).natAbs ∣ (1:ℤ).natAbs from
      ⟨(coeffOrder v z).natAbs, by rw [←h,Int.natAbs_mul]⟩))

end Prime

section Global
variable [NumberField K] (ρ : GaloisAut K →* S₃) [NumberField (L ρ)]
  [Normal K (L ρ)] [NumberField (E ρ)]

omit [NumberField (E ρ)] in
theorem base_ramification (hk : ∀ v : FinitePrime K, (3:𝓞 K) ∈ v.asIdeal →
    ∀ σ : GaloisAut (LocalField v), ρ (restriction (finitePlaceEmbedding v) σ) = 1)
    (w : FinitePrime ↥(L ρ)) (hw : (3:𝓞 ↥(L ρ)) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have hv : (3:𝓞 K) ∈ (underPrime K w).asIdeal := by
    change algebraMap (𝓞 K) (𝓞 ↥(L ρ)) 3 ∈ w.asIdeal
    rw [map_ofNat]
    exact hw
  let : CharZero (LocalField (underPrime K w)) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  exact unramified (underPrime K w) w (in_base ρ (finitePlaceEmbedding _) (hk _ hv))

theorem ramification_three (hk : ∀ v : FinitePrime K, (3:𝓞 K) ∈ v.asIdeal →
    ∀ σ : GaloisAut (LocalField v), ρ (restriction (finitePlaceEmbedding v) σ) = 1)
    (w : FinitePrime ↥(L ρ)) (hw : (3:𝓞 ↥(L ρ)) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx (𝓞 ↥(E ρ)) = 1 := by
  have h := Ideal.ramificationIdx_above_dvd (R:=𝓞 K) (underPrime ↥(E ρ) w).asIdeal w.asIdeal
  rw [base_ramification ρ hk w hw] at h
  exact Nat.eq_one_of_dvd_one h

end Global

end SelmerRank.CubicThreeUnramified

namespace SelmerRank.CubicThreeUnramified
open CubicPermutation CubicTameNorm
variable {K : Type} [Field K] [NumberField K]
variable (ρ : GaloisAut K →* S₃) (hl : IsLocallyConstant ρ)

include hl in
theorem norm_of_kernel [NumberField ↥(E ρ)] (s : GaloisAut K) (hr : ρ s = rot)
    (hk : ∀ v : FinitePrime K, (3:𝓞 K) ∈ v.asIdeal →
      ∀ σ : GaloisAut (LocalField v), ρ (restriction (finitePlaceEmbedding v) σ) = 1)
    (hBW : BarroeroWidmerInput) (b : Module.Basis (Fin 3) ↥(E ρ) ↥(L ρ)) (t : (E ρ)ˣ)
    (ha : ∀ v : FinitePrime ↥(E ρ), ∃ u,
      normAt b (algebraMap ↥(E ρ) (LocalField v)) u = algebraMap ↥(E ρ) (LocalField v) t) :
    ∃ x : (L ρ)ˣ, Algebra.norm ↥(E ρ) (x : L ρ) = (t : E ρ) := by
  let : FiniteDimensional K ↥(L ρ) := (L_data ρ hl).2.1
  let : NumberField ↥(L ρ) := NumberField.of_module_finite K ↥(L ρ)
  let : IsGalois K ↥(L ρ) := (L_data ρ hl).2.2.1
  let : IsGalois ↥(E ρ) ↥(L ρ) := galois_L ρ hl
  exact CubicRayClass.tame_global_norm (degree_L ρ hl hr) (auto ρ s (H_rot ρ hr))
    (auto_ne_one ρ hl s _ hr) hBW (ramification_three ρ hk) b t ha

end SelmerRank.CubicThreeUnramified
