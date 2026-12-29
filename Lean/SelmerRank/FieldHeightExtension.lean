import SelmerRank.FieldHeightPlaces

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField Topology NumberField.LiesOver

namespace SelmerRank

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable {I : Type} [Finite I]

def extendVector (x : I → F) : I → K := fun i => algebraMap F K (x i)

omit [NumberField F] [NumberField K] [Finite I] in
theorem extendVector_ne {x : I → F} (hx : x ≠ 0) : (extendVector x : I → K) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i,(map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr hi⟩

omit [NumberField F] [NumberField K] [Finite I] in
theorem archVectorMax_extension (v : InfinitePlace K) (x : I → F) :
    archVectorMax v (extendVector x) = archVectorMax (v.comap (algebraMap F K)) x := rfl

theorem finiteVectorMax_extension (w : FinitePrime K) (x : I → F) (hx : x ≠ 0) :
    finiteVectorMax w (extendVector x) = finiteVectorMax (underPrime F w) x ^
      (w.asIdeal.ramificationIdx (𝓞 F)*w.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let : Nonempty I := ⟨i⟩
  let v := underPrime F w
  let k := w.asIdeal.ramificationIdx (𝓞 F)*w.asIdeal.inertiaDeg (𝓞 F)
  let f : I → ℝ := fun j => FinitePlace.equivHeightOneSpectrum.symm v (x j)
  have h (j : I) : FinitePlace.equivHeightOneSpectrum.symm w (algebraMap F K (x j)) =
      f j ^ k := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v w (x j)
  change (⨆ j, FinitePlace.equivHeightOneSpectrum.symm w (algebraMap F K (x j))) = (⨆ j, f j)^k
  simp only [h]
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f:=f)
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · exact pow_le_pow_left₀ ((FinitePlace.equivHeightOneSpectrum.symm v).val.nonneg _)
      (Finite.le_ciSup_of_le a le_rfl) _
  · rw [← hj]
    exact Finite.le_ciSup_of_le j le_rfl

theorem finiteVectorLog_extension (w : FinitePrime K) (x : I → F) (hx : x ≠ 0) :
    Real.log (finiteVectorMax w (extendVector x)) =
      (w.asIdeal.ramificationIdx (𝓞 F)*w.asIdeal.inertiaDeg (𝓞 F):ℕ) *
        Real.log (finiteVectorMax (underPrime F w) x) := by
  rw [finiteVectorMax_extension w x hx,Real.log_pow]

theorem finiteVectorLog_sum_extension (x : I → F) (hx : x ≠ 0) :
    (∑ᶠ w : FinitePrime K, Real.log (finiteVectorMax w (extendVector x))) =
      (Module.finrank F K:ℝ)*(∑ᶠ v : FinitePrime F, Real.log (finiteVectorMax v x)) := by
  let f : FinitePrime F → ℝ := fun v => Real.log (finiteVectorMax v x)
  let g : FinitePrime K → ℝ := fun w => Real.log (finiteVectorMax w (extendVector x))
  have hfin : (Function.support f).Finite := finiteVectorLog_finiteSupport hx
  let S := hfin.toFinset
  let T := S.biUnion (primesAbove (K:=K))
  have hsupport : Function.support g ⊆ T := by
    intro w hw
    have he : underPrime F w ∈ S := by
      apply hfin.mem_toFinset.mpr
      by_contra hzero
      apply hw
      exact (finiteVectorLog_extension w x hx).trans (by
        change _ * f (underPrime F w) = 0
        rw [show f (underPrime F w) = 0 from not_not.mp hzero,mul_zero])
    exact Finset.mem_biUnion.mpr ⟨underPrime F w,he,(mem_primesAbove _ _).mpr rfl⟩
  change (∑ᶠ w, g w) = (Module.finrank F K:ℝ)*(∑ᶠ v, f v)
  rw [finsum_eq_sum_of_support_subset _ hsupport,finsum_eq_sum_of_support_subset _ (s:=S)
    (fun v hv => hfin.mem_toFinset.mpr hv),Finset.mul_sum]
  rw [Finset.sum_biUnion (fun v hv v' hv' hne => primesAbove_disjoint hne)]
  apply Finset.sum_congr rfl
  intro v hv
  calc
    _ = ∑ w ∈ primesAbove v, (w.asIdeal.ramificationIdx (𝓞 F)*w.asIdeal.inertiaDeg (𝓞 F):ℕ)*f v := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [show g w = _ from finiteVectorLog_extension w x hx, (mem_primesAbove v w).mp hw]
    _ = _ := by
      rw [← Finset.sum_mul,← Nat.cast_sum,sum_ramification_inertia_primes]

theorem archWeight_sum_extension (v : InfinitePlace F) :
    ∑ w ∈ v.placesOver K, (w.mult:ℝ) = (Module.finrank F K:ℝ)*v.mult := by
  have he : (∑ w ∈ v.placesOver K, w.mult) =
      v.mult*Module.finrank F K := by
    calc
      _ = ∑ w ∈ v.placesOver K, v.mult*v.inertiaDeg w := by
        apply Finset.sum_congr rfl
        intro w hw
        let : w.LiesOver v := Set.mem_toFinset.mp hw
        rw [InfinitePlace.inertiaDeg_eq_finrank,InfinitePlace.mult_mul_finrank]
      _ = _ := by rw [← Finset.mul_sum,InfinitePlace.sum_inertiaDeg_eq_finrank]
  exact_mod_cast he.trans (mul_comm _ _)

omit [Finite I] in
theorem archVectorLog_sum_extension (x : I → F) :
    (∑ w : InfinitePlace K, (w.mult:ℝ)*Real.log (archVectorMax w (extendVector x))) =
      (Module.finrank F K:ℝ)*(∑ v : InfinitePlace F, (v.mult:ℝ)*Real.log (archVectorMax v x)) := by
  let S := fun v : InfinitePlace F => (v.placesOver K).toFinset
  have hmem (v : InfinitePlace F) (w : InfinitePlace K) :
      w ∈ S v ↔ w.comap (algebraMap F K) = v := by
    rw [Set.mem_toFinset]
    constructor
    · intro hw
      let : w.LiesOver v := hw
      exact InfinitePlace.LiesOver.comap_eq w v
    · intro hw
      exact ⟨congrArg Subtype.val hw⟩
  have hu : (Finset.univ.biUnion S) = Finset.univ := by
    ext w
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
    exact ⟨_,(hmem _ _).mpr rfl⟩
  have hd (v v' : InfinitePlace F) (hne : v ≠ v') : Disjoint (S v) (S v') :=
    Finset.disjoint_left.mpr (fun w hw hw' => hne (((hmem v w).mp hw).symm.trans ((hmem v' w).mp hw')))
  rw [← hu,Finset.sum_biUnion (fun v _ v' _ => hd v v'),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = ∑ w ∈ S v, (w.mult:ℝ)*Real.log (archVectorMax v x) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [archVectorMax_extension,(hmem v w).mp hw]
    _ = _ := by rw [← Finset.sum_mul,archWeight_sum_extension]; ring

/-- Heights in the existing atlas are relative to the base number field:
after field extension they scale by the relative degree. -/
theorem logHeight_extension (x : I → F) :
    Height.logHeight (extendVector x : I → K) = (Module.finrank F K:ℝ)*Height.logHeight x := by
  rcases eq_or_ne x 0 with rfl|hx
  · have he : (extendVector (0:I→F) : I → K) = 0 := by funext i; simp [extendVector]
    rw [he,Height.logHeight_zero,Height.logHeight_zero,mul_zero]
  · rw [logHeight_places (extendVector_ne hx),logHeight_places hx,
      archVectorLog_sum_extension,finiteVectorLog_sum_extension x hx,mul_add]

end SelmerRank
