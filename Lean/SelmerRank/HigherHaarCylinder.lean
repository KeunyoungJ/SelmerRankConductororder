import SelmerRank.HigherActualLabels

/-! Finite signed and band integrals on the full adelic product
using the residue mass of the twisted lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
local instance vectorProbability : IsProbabilityMeasure (vectorLaw K (n+1)) := by
  unfold vectorLaw
  infer_instance

theorem cylinder_measurable (I : NonzeroIntegralIdeal K) (r : Residues S I c (n+1)) :
    MeasurableSet (labelResidue S I c ⁻¹' {r}) := by
  have h : labelResidue S I c ⁻¹' {r} =
      ⋂ v : places S I, (fun y : AdelicVectors K (n+1) => y v.val) ⁻¹'
        (localVectorResidue v.val (n+1) (orders S I c v) ⁻¹' {r v}) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
    exact funext_iff
  rw [h]
  exact MeasurableSet.iInter fun v => (localVectorResidue_fiber_measurable _ _ _ _).preimage
    (measurable_pi_apply v.val)

def cylinderMass (I : NonzeroIntegralIdeal K) (r : Residues S I c (n+1)) :=
  (twistedVectorLaw (twist t)).real (twistedResidue (twist t) (places S I) (orders S I c) ⁻¹' {r})

theorem cylinder_mass (I : NonzeroIntegralIdeal K) (r : Residues S I c (n+1)) :
    cylinderMass S c t I r = (vectorLaw K (n+1)).real (labelResidue S I c ⁻¹' {r}) := by
  rw [cylinderMass,Measure.real_def,Measure.real_def,twistedVectorLaw,(twistedVectorEquiv _).map_apply]
  congr 2
  ext x
  change labelResidue S I c ((twistedVectorEquiv (twist t)).symm (twistedVectorEquiv (twist t) x)) = r ↔ _
  rw [MeasurableEquiv.symm_apply_apply]
  rfl

theorem cylinder_sum (I : NonzeroIntegralIdeal K) {A : Type} [Finite A]
    (r : A → Residues S I c (n+1)) (f : A → ℝ) :
    let g := fun x : AdelicVectors K (n+1) => ∑ᶠ z, if labelResidue S I c x = r z then f z else 0
    Integrable g (vectorLaw K (n+1)) ∧
      (∫ x, g x ∂vectorLaw K (n+1)) = ∑ᶠ z, f z * cylinderMass S c t I (r z) := by
  let : Fintype A := Fintype.ofFinite _
  let b := fun z => (labelResidue S I c ⁻¹' {r z}).indicator (fun _ => f z)
  have hb (z) : Integrable (b z) (vectorLaw K (n+1)) :=
    (integrable_const _).indicator (cylinder_measurable S c I (r z))
  intro g
  have he : g = fun x => ∑ z, b z x := by
    funext x
    dsimp only [g]
    rw [finsum_eq_sum_of_fintype]
    simp [b,Set.indicator]
  rw [he,finsum_eq_sum_of_fintype,integral_finsetSum _ (fun z _ => hb z)]
  refine ⟨integrable_finsetSum _ (fun z _ => hb z),Finset.sum_congr rfl (fun z _ => ?_)⟩
  rw [cylinder_mass,integral_indicator (cylinder_measurable S c I (r z)),setIntegral_const,smul_eq_mul,mul_comm]


theorem cylinder_aggregate (J : Finset (NonzeroIntegralIdeal K))
    (A : NonzeroIntegralIdeal K → Type) (hA : ∀ I, Finite (A I))
    (r : ∀ I, A I → Residues S I c (n+1)) (f : ∀ I, A I → ℝ) (a : NonzeroIntegralIdeal K → ℝ) :
    let g := fun x : AdelicVectors K (n+1) => ∑ I ∈ J, a I *
      ∑ᶠ z, if labelResidue S I c x = r I z then f I z else 0
    Integrable g (vectorLaw K (n+1)) ∧
      (∫ x, g x ∂vectorLaw K (n+1)) =
        ∑ I ∈ J, a I * ∑ᶠ z, f I z * cylinderMass S c t I (r I z) := by
  let := hA
  intro g
  have h (I) := cylinder_sum S c t I (r I) (f I)
  have hi (I) : Integrable (fun x => a I * ∑ᶠ z, if labelResidue S I c x = r I z then f I z else 0)
      (vectorLaw K (n+1)) := (h I).1.const_mul _
  refine ⟨integrable_finsetSum _ (fun I _ => hi I),?_⟩
  dsimp only [g]
  rw [integral_finsetSum _ (fun I _ => hi I)]
  exact Finset.sum_congr rfl fun I _ => (integral_const_mul _ _).trans (congrArg (a I * ·) (h I).2)


theorem corrected_integral (hn : 0 < n) (he : 0 < e) (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (ψ : Labels K (n+1) c → ℝ) (Y : ℝ) :
    let f := labelWeight S w (fun y J => ψ (labels D c y (S ∪ J)))
    Integrable (upper D S Y f) (vectorLaw K (n+1)) ∧
      (∫ x, upper D S Y f x ∂vectorLaw K (n+1)) =
        signedCount D S c w Y (fun I z => ψ (labels D c (lift D S I c z.2) (S ∪ z.1.val)) *
          cylinderMass S c t I z.2) + bandCount D S c Y (cylinderMass S c t) := by
  intro f
  let A := (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset
  let B := idealNormInterval (K:=K) Y (Y^2)
  let a := fun (I : NonzeroIntegralIdeal K) (z : Cylinders S I c (n+1)) =>
    coefficient D S I c w z * ψ (labels D c (lift D S I c z.2) (S ∪ z.1.val))
  let b := fun (I : NonzeroIntegralIdeal K) => (3:ℝ)^(idealPrimeSupport I \ S).card
  let g := fun (x : AdelicVectors K (n+1)) => ∑ I ∈ A, (1:ℝ) *
    ∑ᶠ z, if labelResidue S I c x = z.2 then a I z else 0
  let h := fun (x : AdelicVectors K (n+1)) => ∑ I ∈ B, b I *
    ∑ᶠ r, if labelResidue S I c x = r then bandIndicator D S I c r else 0
  have hg := cylinder_aggregate S c t A (fun I => Cylinders S I c (n+1))
    (fun I => finite S I c (n+1)) (fun _ z => z.2) a (fun _ => 1)
  have hh := cylinder_aggregate S c t B (fun I => Residues S I c (n+1))
    (fun I => twistedResidueTuple_finite (places S I) (orders S I c) (n+1))
    (fun _ r => r) (bandIndicator D S · c) b
  have hp : upper D S Y f =ᵐ[vectorLaw K (n+1)] fun x => g x + h x := by
    filter_upwards [D.record_ae hn he] with x hx
    rw [show f = _ from rfl,weighted_expansion D S c hc w hw ψ x hx Y]
    simp only [g,h,a,b,A,B,one_mul]
  refine ⟨(hg.1.add hh.1).congr hp.symm,?_⟩
  rw [integral_congr_ae hp,integral_add hg.1 hh.1,hg.2,hh.2]
  congr 1
  · simp [signedCount,A,a,mul_assoc]
  · apply Finset.sum_congr rfl
    intro I _
    split
    · rfl
    · rename_i hI
      have hz : ∀ r, bandIndicator D S I c r = 0 := fun r => ite_eq_right fun e =>
        hI ⟨e.choose,e.choose_spec.1⟩
      simp [hz]

end SelmerRank.HigherRecord
