import SelmerRank.QuarticRootInertia
import SelmerRank.QuarticDiscSupport

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem BinaryQuartic.localDisc_unit (f : BinaryQuartic K) (v : FinitePrime K)
    (hd : f.discInvariant≠0) (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v)
    (h : quarticLocalDiscOrder f v hf=0) :
    IsUnit ((f.map (algebraMap K (LocalField v))).integralLift v hf).discInvariant := by
  let d := ((f.map (algebraMap K (LocalField v))).integralLift v hf).discInvariant
  have hd' : d≠0 := by
    intro he
    have hh := (f.map (algebraMap K (LocalField v))).integralLift_discInvariant v hf
    change (d:LocalField v)=_ at hh
    rw [he,ZeroMemClass.coe_zero,BinaryQuartic.map_discInvariant] at hh
    exact (map_ne_zero _).mpr hd hh.symm
  apply (adicCompletionIntegers.isUnit_iff_valued_eq_one).mpr
  change localValuation v (d:LocalField v)=1
  rw [localNatOrder_val v d hd']
  change localNatOrder v d=0 at h
  rw [h,residueThreshold]
  simp

theorem BinaryQuartic.integralLift_map (v : FinitePrime K) (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) : (f.integralLift v hf).map (LocalIntegers v).subtype=f := by
  cases f
  rfl

theorem BinaryQuartic.root_restriction_fixed (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (v : FinitePrime K) (hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v)
    (h : quarticLocalDiscOrder f v hf=0) (A : AboveCompletion v)
    (σ : A.val.inertiaSubgroup (LocalField v))
    (p : (f.map (algebraMap K (AlgebraicClosure K))).projectiveRoots) :
    f.rootGaloisPerm (restriction (finitePlaceEmbedding v) σ.val.val) p=p := by
  apply Subtype.ext
  change projectiveLineGaloisMap (restriction (finitePlaceEmbedding v) σ.val.val) p.val=p.val
  rcases projectivePoint_eq_infinity_or_affine p.val with hp|⟨x,hp⟩
  · rw [hp,projectiveLineGaloisMap_infinity]
  · rw [hp,projectiveLineGaloisMap_affine]
    apply congrArg projectiveAffine
    let i := finitePlaceEmbedding v
    apply i.injective
    change i (restriction i σ.val.val x)=i x
    rw [restriction_commutes]
    let g := (f.map (algebraMap K (LocalField v))).integralLift v hf
    have hx := p.property
    rw [hp,BinaryQuartic.mem_projectiveRoots_affine] at hx
    have hroot : ((g.map (LocalIntegers v).subtype).map (algebraMap (LocalField v) _)).eval (i x) 1=0 := by
      have he := (f.map (algebraMap K (AlgebraicClosure K))).map_eval i.toRingHom x 1
      rw [hx,map_zero,map_one] at he
      rw [BinaryQuartic.map_map] at he
      rw [show i.toRingHom.comp (algebraMap K (AlgebraicClosure K))=
          (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))).comp (algebraMap K (LocalField v)) from by
        ext a
        exact i.commutes a] at he
      rw [← BinaryQuartic.map_map] at he
      rw [show g.map (LocalIntegers v).subtype=f.map (algebraMap K (LocalField v)) from
        BinaryQuartic.integralLift_map v _ hf]
      exact he
    exact aboveQuartic_all_affine_roots_fixed v A g (f.localDisc_unit v hd hf h) σ (i x) hroot

theorem quarticTransportAction_inertia {A B : K} (f : quarticInvariantFiber A B)
    (v : FinitePrime K) (hf : (f.val.map (algebraMap K (LocalField v))).IsLocalIntegral v)
    (h : quarticLocalDiscOrder f.val v hf=0) :
    LocalInertiaFixes v (quarticTransportAction f).field := by
  intro V σ
  rw [FiniteGaloisAction.fixingSubgroup]
  change quarticTransportPerm f (restriction (finitePlaceEmbedding v) σ.val.val)=1
  ext p : 1
  change (quarticTransportRoots f).symm (f.val.rootGaloisPerm _ (quarticTransportRoots f p))=p
  rw [f.val.root_restriction_fixed f.property.2.2 v hf h V σ]
  exact (quarticTransportRoots f).symm_apply_apply p

theorem prime_dvd_primeSetNorm_nat {p : ℕ} (hp : p.Prime)
    (S : Finset (FinitePrime K)) (v : FinitePrime K) (hv : v∈S)
    (h : (p:𝓞 K)∈v.asIdeal) : p∣∏ w∈S,w.asIdeal.absNorm := by
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have : v.asIdeal.LiesOver (Ideal.span {(p:ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top hp').mpr (by simpa using h)
  have hn : p∣v.asIdeal.absNorm := by
    rw [← Ideal.natAbs_pow_inertiaDeg (p:ℤ)]
    simpa using dvd_pow_self p (Ideal.inertiaDeg_pos v.asIdeal ℤ).ne'
  exact hn.trans (Finset.dvd_prod_of_mem (fun w=>w.asIdeal.absNorm) hv)

/-- The root action field can ramify only at rational primes below the
finite-place support of the actual quartic discriminant and the base
field discriminant, using the common local-to-global inertia criterion. -/
theorem quarticTransportAction_supportedDiscriminant (hI : LocalInertiaCriterion K)
    {A B : K} (f : quarticInvariantFiber A B) (S : Finset (FinitePrime K))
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
  exact hI L v (quarticTransportAction_inertia f v (hf v) (hs v hnot))

end SelmerRank
