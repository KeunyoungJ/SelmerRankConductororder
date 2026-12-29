import SelmerRank.QuadraticPointSplitting

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option pp.universes false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

section QuadraticAutomorphisms

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
local notation "L" => QuadraticField d h

theorem quadraticAut_exists_nontrivial : ∃ σ : L ≃ₐ[K] L, σ ≠ 1 := by
  have hc := IsGalois.card_aut_eq_finrank (F:=K) (E:=L)
  rw [quadraticField_finrank d h] at hc
  by_contra! hh
  have hsub : Subsingleton (L ≃ₐ[K] L) := ⟨fun x y => (hh x).trans (hh y).symm⟩
  let : Unique (L ≃ₐ[K] L) := ⟨⟨1⟩,hh⟩
  have hcard : Nat.card (L ≃ₐ[K] L) = 1 := Nat.card_unique
  omega

theorem quadraticAut_cases (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) (τ : L ≃ₐ[K] L) :
    τ=1 ∨ τ=σ := by
  let := Fintype.ofFinite (L ≃ₐ[K] L)
  have hcard : Fintype.card (L ≃ₐ[K] L) = 2 := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,quadraticField_finrank d h]
  have he : ({1,σ}:Finset (L ≃ₐ[K] L)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard,show (1:L ≃ₐ[K] L) ≠ σ from Ne.symm hσ]
  have ht : τ ∈ ({1,σ}:Finset (L ≃ₐ[K] L)) := by rw [he]; simp
  simpa using ht


end QuadraticAutomorphisms

section PointGroups

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (W V : WeierstrassCurve F) (σ : E ≃ₐ[F] E)
    (hσ : ∀ τ : E ≃ₐ[F] E, τ=1 ∨ τ=σ)
    (hs : σ*σ=1)
    (e : (V⁄E).toAffine.Point ≃+ (W⁄E).toAffine.Point)
    (he : ∀ P, finiteExtensionGaloisMap W σ (e P) = -(e (finiteExtensionGaloisMap V σ P)))

omit [FiniteDimensional F E] [IsGalois F E] in
theorem finiteGaloisPointMap_one (P : (W⁄E).toAffine.Point) :
    finiteExtensionGaloisMap W (1:E ≃ₐ[F] E) P = P := by
  cases P <;> rfl

omit [FiniteDimensional F E] [IsGalois F E] in
theorem finiteGaloisPointMap_mul (P : (W⁄E).toAffine.Point) (τ : E ≃ₐ[F] E) :
    finiteExtensionGaloisMap W σ (finiteExtensionGaloisMap W τ P) =
      finiteExtensionGaloisMap W (σ*τ) P :=
  Affine.Point.map_map τ.toAlgHom σ.toAlgHom P

omit [FiniteDimensional F E] [IsGalois F E] in
include hs in
theorem pointGaloisInvolutive (P : (W⁄E).toAffine.Point) :
    finiteExtensionGaloisMap W σ (finiteExtensionGaloisMap W σ P) = P := by
  rw [finiteGaloisPointMap_mul,hs,finiteGaloisPointMap_one]

def fixedPointEquiv : W.toAffine.Point ≃+ fixedPoints (finiteExtensionGaloisMap W σ) :=
  AddEquiv.ofBijective ((finiteExtensionPointMap (L:=E) W).codRestrict _ (fun P => by
    change finiteExtensionGaloisMap W σ (finiteExtensionPointMap W P)=finiteExtensionPointMap W P
    exact (finiteExtensionPointMap_fixed W _).mp ⟨P,rfl⟩ σ))
    ⟨fun _ _ h => finiteExtensionPointMap_injective W (congrArg Subtype.val h),
     fun a => by
       have hh : ∀ τ : E ≃ₐ[F] E, finiteExtensionGaloisMap W τ a.val = a.val := by
         intro τ
         rcases hσ τ with hτ|hτ
         · rw [hτ]; exact finiteGaloisPointMap_one W a.val
         · rw [hτ]; exact a.property
       obtain ⟨P,hP⟩ := (finiteExtensionPointMap_fixed W a.val).mpr hh
       exact ⟨P,Subtype.ext hP⟩⟩

def antiPointMap : V.toAffine.Point →+ antiFixedPoints (finiteExtensionGaloisMap W σ) :=
  (e.toAddMonoidHom.comp (finiteExtensionPointMap (L:=E) V)).codRestrict _ (fun P => by
    change finiteExtensionGaloisMap W σ (e (finiteExtensionPointMap V P)) =
      -(e (finiteExtensionPointMap V P))
    rw [he,(finiteExtensionPointMap_fixed V _).mp ⟨P,rfl⟩ σ])

def antiPointEquiv : V.toAffine.Point ≃+ antiFixedPoints (finiteExtensionGaloisMap W σ) :=
  AddEquiv.ofBijective (antiPointMap W V σ e he)
    ⟨fun P Q h => finiteExtensionPointMap_injective V (e.injective (congrArg Subtype.val h)),
      fun a => by
        let b := e.symm a.val
        have hb : e b = a.val := e.apply_symm_apply _
        have hfix : ∀ τ : E ≃ₐ[F] E, finiteExtensionGaloisMap V τ b = b := by
          intro τ
          rcases hσ τ with hτ|hτ
          · rw [hτ]; exact finiteGaloisPointMap_one V b
          · rw [hτ]
            apply e.injective
            have hh := he b
            rw [hb,show finiteExtensionGaloisMap W σ a.val = -a.val from a.property] at hh
            exact (neg_injective hh).symm.trans hb.symm
        obtain ⟨P,hP⟩ := (finiteExtensionPointMap_fixed V b).mpr hfix
        refine ⟨P,Subtype.ext ?_⟩
        change e (finiteExtensionPointMap V P) = _
        rw [hP,hb]⟩

def quadraticSumMap : W.toAffine.Point × V.toAffine.Point →+ (W⁄E).toAffine.Point :=
  (plusMinusSum (finiteExtensionGaloisMap W σ)).comp
    ((fixedPointEquiv W σ hσ).prodCongr (antiPointEquiv W V σ hσ e he)).toAddMonoidHom

def quadraticDifferenceMap : (W⁄E).toAffine.Point →+ W.toAffine.Point × V.toAffine.Point :=
  (((fixedPointEquiv W σ hσ).prodCongr (antiPointEquiv W V σ hσ e he)).symm.toAddMonoidHom).comp
    (plusMinusTrace (finiteExtensionGaloisMap W σ) (pointGaloisInvolutive W σ hs))

theorem quadraticSum_difference (P : (W⁄E).toAffine.Point) :
    quadraticSumMap W V σ hσ e he (quadraticDifferenceMap W V σ hσ hs e he P) = 2 • P := by
  unfold quadraticSumMap quadraticDifferenceMap
  change plusMinusSum _ (((fixedPointEquiv W σ hσ).prodCongr (antiPointEquiv W V σ hσ e he))
    (((fixedPointEquiv W σ hσ).prodCongr (antiPointEquiv W V σ hσ e he)).symm (plusMinusTrace _ (pointGaloisInvolutive W σ hs) P))) = _
  rw [AddEquiv.apply_symm_apply,plusMinusSum_trace]

theorem quadraticDifference_sum (P : W.toAffine.Point × V.toAffine.Point) :
    quadraticDifferenceMap W V σ hσ hs e he (quadraticSumMap W V σ hσ e he P) = 2 • P := by
  unfold quadraticDifferenceMap quadraticSumMap
  change ((fixedPointEquiv W σ hσ).prodCongr (antiPointEquiv W V σ hσ e he)).symm
    (plusMinusTrace _ (pointGaloisInvolutive W σ hs) (plusMinusSum _ (((fixedPointEquiv W σ hσ).prodCongr (antiPointEquiv W V σ hσ e he)) P))) = _
  rw [plusMinusTrace_sum,map_nsmul,AddEquiv.symm_apply_apply]

end PointGroups

section ActualTwist

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
local notation "L" => QuadraticField d h

theorem quadraticAut_sq (σ : L ≃ₐ[K] L) : σ*σ=1 := by
  ext z
  exact quadraticAut_involutive d h σ z

theorem quadraticTwist_two_composites (p : Pair K) :
    ∃ (f : (shortCurve p).toAffine.Point × (shortCurve (twistPair d p)).toAffine.Point →+
        ((shortCurve p)⁄L).toAffine.Point)
      (g : ((shortCurve p)⁄L).toAffine.Point →+
        (shortCurve p).toAffine.Point × (shortCurve (twistPair d p)).toAffine.Point),
      (∀ P, f (g P) = 2 • P) ∧ (∀ P, g (f P) = 2 • P) := by
  obtain ⟨σ,hσ⟩ := quadraticAut_exists_nontrivial d h
  let W := shortCurve p
  let V := shortCurve (twistPair d p)
  let e := quadraticTwistPointEquiv d h p
  let hs := quadraticAut_cases d h σ hσ
  let hsq := quadraticAut_sq d h σ
  let he := quadraticTwistPoint_anti d h p σ hσ
  exact ⟨quadraticSumMap (F:=K) (E:=L) W V σ hs e he,
    quadraticDifferenceMap (F:=K) (E:=L) W V σ hs hsq e he,
    quadraticSum_difference (F:=K) (E:=L) W V σ hs hsq e he,
    quadraticDifference_sum (F:=K) (E:=L) W V σ hs hsq e he⟩

end ActualTwist

end SelmerRank
