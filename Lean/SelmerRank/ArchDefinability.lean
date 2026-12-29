import SelmerRank.RealExpFamily
import SelmerRank.IdealCovolume

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace NumberField.mixedEmbedding
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev RealExpComplex (E : Type) [AddCommGroup E] [Module ℝ E] (f : E → ℂ) : Prop :=
  RealExpScalar E (fun x => (f x).re) ∧ RealExpScalar E (fun x => (f x).im)

namespace RealExpComplex
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem const (c : ℂ) : RealExpComplex E (fun _ => c) :=
  ⟨RealExpScalar.const _,RealExpScalar.const _⟩

theorem linear (l : E →ₗ[ℝ] ℂ) : RealExpComplex E l :=
  ⟨RealExpScalar.linear (Complex.reLm.comp l),RealExpScalar.linear (Complex.imLm.comp l)⟩

theorem add {f g : E → ℂ} (hf : RealExpComplex E f) (hg : RealExpComplex E g) :
    RealExpComplex E (fun x => f x+g x) :=
  ⟨by simpa only [Complex.add_re] using hf.1.add hg.1,by simpa only [Complex.add_im] using hf.2.add hg.2⟩

theorem mul {f g : E → ℂ} (hf : RealExpComplex E f) (hg : RealExpComplex E g) :
    RealExpComplex E (fun x => f x*g x) :=
  ⟨by simpa only [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2),
    by simpa only [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem pow {f : E → ℂ} (hf : RealExpComplex E f) (n : ℕ) :
    RealExpComplex E (fun x => f x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (E:=E) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem norm {f : E → ℂ} (hf : RealExpComplex E f) :
    RealExpScalar E (fun x => ‖f x‖) := by
  simpa only [Complex.norm_def,Complex.normSq_apply,pow_two] using ((hf.1.mul hf.1).add (hf.2.mul hf.2)).sqrt

end RealExpComplex

def realPlaceLinear (v : RealPlaces K) : mixedSpace K →ₗ[ℝ] ℝ :=
  (LinearMap.proj (R:=ℝ) (φ:=fun _ : RealPlaces K => ℝ) v).comp (LinearMap.fst ℝ _ _)

def complexPlaceLinear (v : ComplexPlaces K) : mixedSpace K →ₗ[ℝ] ℂ :=
  (LinearMap.proj (R:=ℝ) (φ:=fun _ : ComplexPlaces K => ℂ) v).comp (LinearMap.snd ℝ _ _)

omit [NumberField K] in
theorem normAtPlace_definable (v : InfinitePlace K) :
    RealExpScalar (mixedSpace K) (normAtPlace v) := by
  rcases isReal_or_isComplex v with hv|hv
  · have h := (RealExpScalar.linear (realPlaceLinear ⟨v,hv⟩)).abs
    convert h using 1
    funext p
    rw [normAtPlace_apply_of_isReal hv,Real.norm_eq_abs]
    rfl
  · have h := (RealExpComplex.linear (complexPlaceLinear ⟨v,hv⟩)).norm
    convert h using 1
    funext p
    rw [normAtPlace_apply_of_isComplex hv]
    rfl

theorem placeHeight_definable (v : InfinitePlace K) :
    RealExpScalar (ArchPair K) (fun p => placeHeight p v) := by
  exact ((normAtPlace_definable v).comp (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K)) |>.pow 3).max
    ((normAtPlace_definable v).comp (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K)) |>.pow 2)

theorem archHeight_definable : RealExpScalar (ArchPair K) archPairHeight :=
  RealExpScalar.prod Finset.univ (fun v p => placeHeight p v ^ v.mult)
    (fun v _ => (placeHeight_definable v).pow _)

theorem archDisc_definable (v : InfinitePlace K) :
    RealExpScalar (ArchPair K) (fun p => normAtPlace v (archDiscriminant p)) := by
  rw [show (fun p : ArchPair K => normAtPlace v (archDiscriminant p)) =
      fun p => 16*normAtPlace v (archForm p) by funext p; exact archDisc_norm p v]
  apply (RealExpScalar.const 16).mul
  rcases isReal_or_isComplex v with hr|hc
  · let A := (realPlaceLinear ⟨v,hr⟩).comp (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K))
    let B := (realPlaceLinear ⟨v,hr⟩).comp (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K))
    have h := (((RealExpScalar.const 4).mul ((RealExpScalar.linear A).pow 3)).add
      ((RealExpScalar.const 27).mul ((RealExpScalar.linear B).pow 2))).abs
    convert h using 1
    funext p
    rw [normAtPlace_apply_of_isReal hr,Real.norm_eq_abs]
    rfl
  · let A := (complexPlaceLinear ⟨v,hc⟩).comp (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K))
    let B := (complexPlaceLinear ⟨v,hc⟩).comp (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K))
    have h := (((RealExpComplex.const 4).mul ((RealExpComplex.linear A).pow 3)).add
      ((RealExpComplex.const 27).mul ((RealExpComplex.linear B).pow 2))).norm
    convert h using 1
    funext p
    rw [normAtPlace_apply_of_isComplex hc]
    rfl

theorem archRatio_definable : RealExpScalar (ArchPair K) archRatio :=
  RealExpScalar.prod Finset.univ (fun v p => (normAtPlace v (archDiscriminant p)/placeHeight p v)^v.mult)
    (fun v _ => ((archDisc_definable v).div (placeHeight_definable v)).pow _)

theorem archRegular_definable : RealExpRegion (ArchPair K) archRegular := by
  apply RealExpRegion.all (fun v p => 0 < normAtPlace v p.1 ∧ 0 < normAtPlace v p.2 ∧
    0 < normAtPlace v (archDiscriminant p))
  intro v
  exact (RealExpRegion.lt (RealExpScalar.const 0) ((normAtPlace_definable v).comp (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K)))).and
    ((RealExpRegion.lt (RealExpScalar.const 0) ((normAtPlace_definable v).comp (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K)))).and
      (RealExpRegion.lt (RealExpScalar.const 0) (archDisc_definable v)))

theorem archCenter_definable (v : {w : InfinitePlace K // w ≠ w₀}) :
    RealExpScalar (ArchPair K) (fun p => archCenter p v) :=
  ((RealExpScalar.const _).mul ((placeHeight_definable v.val).log.sub
    (archHeight_definable.log.div (RealExpScalar.const _)))).div (RealExpScalar.const _)

theorem archCenter_coord_definable (i : Fin (Units.rank K)) :
    RealExpScalar (ArchPair K) (fun p => (unitRegionBasis K).repr (archCenter p) i) := by
  let l := (unitRegionBasis K).coord i
  let b := Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀}
  have he (p : ArchPair K) : l (archCenter p) = ∑ v, archCenter p v * l (b v) := by
    calc
      _ = ∑ v, l (archCenter p v • b v) := by
        rw [← map_sum]
        congr 1
        exact (b.sum_repr (archCenter p)).symm
      _ = _ := by simp
  change RealExpScalar _ (fun p => l (archCenter p))
  simp_rw [he]
  exact RealExpScalar.sum Finset.univ _ (fun v _ => (archCenter_definable v).mul (RealExpScalar.const _))

theorem archUnitRegion_definable : RealExpRegion (ArchPair K) archUnitRegion := by
  unfold archUnitRegion
  simp_rw [ZSpan.mem_fundamentalDomain,Set.mem_Ico]
  exact RealExpRegion.all _ (fun i =>
    (RealExpRegion.le (RealExpScalar.const 0) (archCenter_coord_definable i)).and
    (RealExpRegion.lt (archCenter_coord_definable i) (RealExpScalar.const 1)))

theorem archDomain_definable : RealExpRegion (ArchPair K) archDomain :=
  archRegular_definable.and archUnitRegion_definable

end SelmerRank
