import SelmerRank.QuarticGlobalRootReduction

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "j" => algebraMap K Ω

theorem quarticTransportAction_mem_ker {A B : K} (f : quarticInvariantFiber A B) (σ : GaloisAut K) :
    σ∈(quarticTransportAction f).val.ker ↔ ∀ p : (f.val.map j).projectiveRoots, f.val.rootGaloisPerm σ p=p := by
  change quarticTransportPerm f σ=1 ↔ _
  constructor
  · intro h p
    let e := quarticTransportRoots f
    have he := congrArg (fun τ : Equiv.Perm (CanonicalQuarticRoots A B)=>τ (e.symm p)) h
    change e.symm (f.val.rootGaloisPerm σ (e (e.symm p)))=e.symm p at he
    rw [e.apply_symm_apply] at he
    exact e.symm.injective he
  · intro h
    ext p : 1
    change (quarticTransportRoots f).symm (f.val.rootGaloisPerm σ (quarticTransportRoots f p))=p
    rw [h]
    exact (quarticTransportRoots f).symm_apply_apply p

theorem quarticTransportAction_root_mem_field {A B : K} (f : quarticInvariantFiber A B) (x : Ω)
    (hx : (f.val.map j).eval x 1=0) :
    x∈(quarticTransportAction f).field := by
  apply (IntermediateField.mem_fixedField_iff _ x).mpr
  intro σ hσ
  let p : (f.val.map j).projectiveRoots := ⟨projectiveAffine x,(BinaryQuartic.mem_projectiveRoots_affine _ _).mpr hx⟩
  have he := (quarticTransportAction_mem_ker f σ).mp hσ p
  have h := congrArg Subtype.val he
  change projectiveLineGaloisMap σ (projectiveAffine x)=projectiveAffine x at h
  rw [projectiveLineGaloisMap_affine] at h
  exact projectiveAffine_injective h

/-- A prime above a good quartic discriminant prime has trivial inertia
directly in the finite field of the root permutation action. -/
theorem quarticTransportAction_unramified {A B : K} (f : quarticInvariantFiber A B)
    (v : FinitePrime K) (hf : (f.val.map (algebraMap K (LocalField v))).IsLocalIntegral v)
    (h : quarticLocalDiscOrder f.val v hf=0) :
    letI : FiniteDimensional K (quarticTransportAction f).field := (quarticTransportAction f).finite_galois.1
    letI : NumberField (quarticTransportAction f).field := NumberField.of_module_finite K _
    Algebra.IsUnramifiedIn (𝓞 (quarticTransportAction f).field) v.asIdeal := by
  let ρ := quarticTransportAction f
  let L := ρ.field
  obtain ⟨hfin,hgal⟩ := ρ.finite_galois
  let : FiniteDimensional K L := hfin
  let : IsGalois K L := hgal
  let : NumberField L := NumberField.of_module_finite K L
  intro P hP hPv
  have hne : P≠⊥ := by
    intro he
    have hh : v.asIdeal=P.under (𝓞 K) := Ideal.over_def P v.asIdeal
    apply v.ne_bot
    rw [hh,he,Ideal.under,Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L)) (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
  let w : FinitePrime L := ⟨P,hP,hne⟩
  let : w.asIdeal.LiesOver v.asIdeal := hPv
  have htriv (σ : P.inertia (L≃ₐ[K]L)) : σ=1 := by
    let τ : GaloisAut K := σ.val.liftNormal Ω
    have hτ : τ.restrictNormal L=σ.val := AlgEquiv.restrict_liftNormal Ω σ.val
    have hfix : τ∈ρ.val.ker := by
      apply (quarticTransportAction_mem_ker f τ).mpr
      intro p
      apply Subtype.ext
      change projectiveLineGaloisMap τ p.val=p.val
      rcases projectivePoint_eq_infinity_or_affine p.val with hp|⟨x,hp⟩
      · rw [hp,projectiveLineGaloisMap_infinity]
      · rw [hp,projectiveLineGaloisMap_affine]
        apply congrArg projectiveAffine
        have hx := p.property
        rw [hp,BinaryQuartic.mem_projectiveRoots_affine] at hx
        let x₀ : L := ⟨x,quarticTransportAction_root_mem_field f x hx⟩
        have hx₀ : (f.val.map (algebraMap K L)).eval x₀ 1=0 := by
          apply (algebraMap L Ω).injective
          rw [← BinaryQuartic.map_eval_ring,map_one,map_zero,BinaryQuartic.map_map,
            ← IsScalarTower.algebraMap_eq]
          exact hx
        have he := quarticGlobal_affine_root_fixed f.val f.property.2.2 v w hf h σ x₀ hx₀
        change τ (algebraMap L Ω x₀)=algebraMap L Ω x₀
        rw [← AlgEquiv.restrictNormal_commutes τ L x₀,hτ,he]
    have hfixL : τ∈L.fixingSubgroup := by
      rw [FiniteGaloisAction.fixingSubgroup]
      exact hfix
    apply Subtype.ext
    rw [← hτ]
    ext a : 1
    apply Subtype.ext
    change algebraMap L Ω (τ.restrictNormal L a)=a.val
    rw [AlgEquiv.restrictNormal_commutes]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfixL a.val a.property
  let : Subsingleton (P.inertia (L≃ₐ[K]L)) := ⟨fun a b=>(htriv a).trans (htriv b).symm⟩
  have hcard : Nat.card (P.inertia (L≃ₐ[K]L))=1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨1⟩⟩
  have he := Ideal.card_inertia_eq_ramificationIdxIn (G:=(L≃ₐ[K]L)) v.asIdeal P
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P (L≃ₐ[K]L)]
  exact he.symm.trans hcard

/-- The actual root field support, with no local-to-global inertia
comparison assumption. -/
theorem quarticTransportAction_supportedDiscriminant_actual {A B : K}
    (f : quarticInvariantFiber A B) (S : Finset (FinitePrime K))
    (hf : ∀ v, (f.val.map (algebraMap K (LocalField v))).IsLocalIntegral v)
    (hs : ∀ v∉S, quarticLocalDiscOrder f.val v (hf v)=0) :
    supportedDiscriminant ((NumberField.discr K).natAbs*(∏ v∈S,v.asIdeal.absNorm))
      (quarticTransportAction f).absoluteField := by
  intro p hp hd
  let ρ := quarticTransportAction f
  let L := ρ.field
  obtain ⟨hfd,hgal⟩ := ρ.finite_galois
  let : NumberField L := NumberField.of_module_finite K L
  let : IsGalois K L := hgal
  have heq : NumberField.discr L=NumberField.discr ρ.absoluteField.val :=
    NumberField.discr_eq_discr_of_algEquiv L ((L.restrictScalars ℚ).equivMap (absoluteEmbedding K))
  change (p:ℤ)∣NumberField.discr ρ.absoluteField.val at hd
  rw [← heq] at hd
  by_contra h
  rw [hp.dvd_mul,not_or] at h
  have hK : ¬ (p:ℤ)∣NumberField.discr K := by simpa [← Int.natAbs_dvd_natAbs] using h.1
  apply (not_dvd_discr_of_unramified (L:=L) hp hK _) hd
  intro v hv
  have hnot : v∉S := fun hv'=>h.2 (prime_dvd_primeSetNorm_nat hp S v hv' hv)
  exact quarticTransportAction_unramified f v (hf v) (hs v hnot)

end SelmerRank
