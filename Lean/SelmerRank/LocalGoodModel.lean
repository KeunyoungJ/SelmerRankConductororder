import SelmerRank.PointReduction

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def aboveCompletionMap (A : AboveCompletion v) : LocalIntegers v →+* A.val :=
  ((algebraMap (LocalField v) (AlgebraicClosure (LocalField v))).comp
    (Valued.v (R := LocalField v)).valuationSubring.subtype).codRestrict A.val.toSubring
    (by intro x; change algebraMap (LocalField v) (AlgebraicClosure (LocalField v)) x.val ∈ A.val
        change x.val ∈ A.val.comap _; rw [A.property]; exact x.property)

theorem residue_nat_ne_zero_above (A : AboveCompletion v) (m : ℕ)
    (hm : (m : 𝓞 K) ∉ v.asIdeal) : (m : IsLocalRing.ResidueField A.val) ≠ 0 := by
  have hz : (m : LocalResidue v) ≠ 0 := fun h => hm ((residue_nat_eq_zero_iff v m).mp h)
  have hu : IsUnit (m : LocalIntegers v) := IsLocalRing.notMem_maximalIdeal.mp
    (fun h => hz (by simpa using (IsLocalRing.residue_eq_zero_iff _).mpr h))
  have hu' := hu.map (aboveCompletionMap v A)
  rw [map_natCast] at hu'
  have hu'' := hu'.map (IsLocalRing.residue A.val)
  rwa [map_natCast,isUnit_iff_ne_zero] at hu''

theorem goodIntegralModel_elliptic (M : WeierstrassCurve (LocalField v))
    (h : HasGoodReduction (LocalIntegers v) M) :
    (M.integralModel (LocalIntegers v)).IsElliptic := by
  let := h
  have he := (hasGoodReduction_iff_isElliptic_reduction (R := LocalIntegers v) (W := M)).mp h
  have hun := (isElliptic_iff _).mp he
  change IsUnit ((M.integralModel (LocalIntegers v)).map (IsLocalRing.residue (LocalIntegers v))).Δ at hun
  rw [map_Δ,isUnit_iff_ne_zero] at hun
  exact (isElliptic_iff _).mpr (IsLocalRing.notMem_maximalIdeal.mp
    (fun hm => hun ((IsLocalRing.residue_eq_zero_iff _).mpr hm)))

def aboveGoodModel (A : AboveCompletion v) (M : WeierstrassCurve (LocalField v))
    (h : HasGoodReduction (LocalIntegers v) M) : WeierstrassCurve A.val :=
  (M.integralModel (LocalIntegers v)).map (aboveCompletionMap v A)

theorem aboveGoodModel_elliptic (A : AboveCompletion v) (M : WeierstrassCurve (LocalField v))
    (h : HasGoodReduction (LocalIntegers v) M) :
    (aboveGoodModel v A M h).IsElliptic := by
  unfold aboveGoodModel
  apply (isElliptic_iff _).mpr
  rw [map_Δ]
  exact ((isElliptic_iff _).mp (goodIntegralModel_elliptic v M h)).map _

theorem aboveGoodModel_baseChange (A : AboveCompletion v) (M : WeierstrassCurve (LocalField v))
    (h : HasGoodReduction (LocalIntegers v) M) :
    (aboveGoodModel v A M h).map A.val.subtype = M⁄(AlgebraicClosure (LocalField v)) := by
  unfold aboveGoodModel
  rw [map_map,show A.val.subtype.comp (aboveCompletionMap v A) =
    (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))).comp (algebraMap (LocalIntegers v) (LocalField v)) from rfl,
    ← map_map]
  change ((M.integralModel (LocalIntegers v))⁄(LocalField v))⁄(AlgebraicClosure (LocalField v)) = _
  rw [baseChange_integralModel_eq]

def aboveGoodPointEquiv (A : AboveCompletion v) (M : WeierstrassCurve (LocalField v))
    (h : HasGoodReduction (LocalIntegers v) M) :
    GeometricPoints M ≃+ (aboveGoodModel v A M h |>.map A.val.subtype).toAffine.Point :=
  Affine.Point.equivOfEq (aboveGoodModel_baseChange v A M h).symm

/-- The inertial action on the actual point preserves its reduction.
This checks the integral and the infinity cases of the coordinate formula. -/
theorem aboveGood_reduction_inertia (A : AboveCompletion v)
    (M : WeierstrassCurve (LocalField v)) (h : HasGoodReduction (LocalIntegers v) M)
    (σ : A.val.inertiaSubgroup (LocalField v)) (Q : GeometricPoints M) :
    let W := aboveGoodModel v A M h
    letI := aboveGoodModel_elliptic v A M h
    pointReduction A.val W (aboveGoodPointEquiv v A M h (galoisPointMap M σ.val.val Q)) =
      pointReduction A.val W (aboveGoodPointEquiv v A M h Q) := by
  let W := aboveGoodModel v A M h
  let : W.IsElliptic := aboveGoodModel_elliptic v A M h
  let e := aboveGoodPointEquiv v A M h
  change pointReduction A.val W (e (galoisPointMap M σ.val.val Q)) =
    pointReduction A.val W (e Q)
  cases Q with
  | zero =>
    change pointReduction A.val W (e (galoisPointMap M σ.val.val 0)) = pointReduction A.val W (e 0)
    rw [map_zero]
  | some x y hxy =>
    change pointReduction A.val W (e (.some (σ.val.val x) (σ.val.val y) _)) =
      pointReduction A.val W (e (.some x y hxy))
    dsimp only [e,aboveGoodPointEquiv]
    erw [Affine.Point.equivOfEq_some,Affine.Point.equivOfEq_some]
    by_cases hi : x ∈ A.val ∧ y ∈ A.val
    · have hxi := (inertia_mem_valuationRing_iff A.val σ x).mpr hi.1
      have hyi := (inertia_mem_valuationRing_iff A.val σ y).mpr hi.2
      obtain ⟨h₁,he₁⟩ := pointReduction_some_integral A.val W _ hxi hyi
      obtain ⟨h₂,he₂⟩ := pointReduction_some_integral A.val W _ hi.1 hi.2
      rw [he₁,he₂,Affine.Point.some.injEq]
      exact ⟨inertia_residue_coord A.val σ x hi.1,inertia_residue_coord A.val σ y hi.2⟩
    · have hnot : ¬ (σ.val.val x ∈ A.val ∧ σ.val.val y ∈ A.val) := by
        simpa only [inertia_mem_valuationRing_iff A.val σ] using hi
      rw [pointReduction_some_nonintegral A.val W _ hnot,pointReduction_some_nonintegral A.val W _ hi]

theorem goodLocal_fixes_division (hR : ReductionLawInput K) (A : AboveCompletion v)
    (M : WeierstrassCurve (LocalField v)) (h : HasGoodReduction (LocalIntegers v) M)
    (σ : A.val.inertiaSubgroup (LocalField v)) {m : ℕ} (hm : (m : 𝓞 K) ∉ v.asIdeal)
    (Q : GeometricPoints M) (hQ : galoisPointMap M σ.val.val (m • Q) = m • Q) :
    galoisPointMap M σ.val.val Q = Q := by
  let W := aboveGoodModel v A M h
  let : W.IsElliptic := aboveGoodModel_elliptic v A M h
  let e := aboveGoodPointEquiv v A M h
  obtain ⟨ρ,hρ,hker⟩ := hR v A W
  let P := e (galoisPointMap M σ.val.val Q-Q)
  have hP : m • P = 0 := by
    dsimp [P]
    rw [← map_nsmul,nsmul_sub,← map_nsmul,hQ,sub_self,map_zero]
  have hred : ρ P = 0 := by
    dsimp [P]
    rw [map_sub,map_sub,hρ,hρ]
    exact sub_eq_zero.mpr (aboveGood_reduction_inertia v A M h σ Q)
  have hzero := hker m (residue_nat_ne_zero_above v A m hm) P hP hred
  apply sub_eq_zero.mp
  apply e.injective
  rw [map_zero]
  exact hzero

end SelmerRank
