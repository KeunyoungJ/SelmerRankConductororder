import SelmerRank.QuadricIntegralGroup
import SelmerRank.QuadricWeilTangent

/-! Coordinates on the double-pivot open set. Clearing both upper-left
entries identifies the independent parameters with the original
trace-free chart. Reduction is compatible with every coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3600
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank.QuadricIntegralChart
open QuadricIntegralGroup QuadricWeilTangent

variable {R S : Type} [CommRing R] [CommRing S]

def tangent (t : Fin 18 → R) : QuadricWeilTangent.Pair R := ∑ i, t i • chart i

theorem tangent_trace (t : Fin 18 → R) :
    (tangent t).1.trace = 0 ∧ (tangent t).2.trace = 0 := by
  simp [tangent,Prod.fst_sum,Prod.snd_sum,Matrix.trace_sum,Matrix.trace_smul,
    (fun i => (chart_trace (R:=R) i).1),(fun i => (chart_trace (R:=R) i).2)]

theorem tangent_injective : Function.Injective (tangent (R:=R)) := by
  intro t u he
  have h : ∑ i, (t i - u i) • chart (R:=R) i = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  exact funext fun i => sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (chart_independent (R:=R)) (fun j => t j - u j) h i)

theorem chart_map (f : R →+* S) (i : Fin 18) :
    (chart i).1.map f = (chart i).1 ∧ (chart i).2.map f = (chart i).2 := by
  unfold chart
  cases quadricChartIndex.symm i <;>
    simp [chartSpanDirection,chartCongruenceDirection,slChartTangent_map']

theorem tangent_map (f : R →+* S) (t : Fin 18 → R) :
    (tangent t).1.map f = (tangent (f ∘ t)).1 ∧ (tangent t).2.map f = (tangent (f ∘ t)).2 := by
  constructor
  · ext i j
    have h (l : Fin 18) : f ((chart l).1 i j) = (chart l).1 i j :=
      congrArg (fun A => A i j) (chart_map f l).1
    simp only [tangent,Prod.fst_sum,Prod.smul_fst,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_sum,map_mul,h,Function.comp_apply]
  · ext i j
    have h (l : Fin 18) : f ((chart l).2 i j) = (chart l).2 i j :=
      congrArg (fun A => A i j) (chart_map f l).2
    simp only [tangent,Prod.snd_sum,Prod.smul_snd,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_sum,map_mul,h,Function.comp_apply]

variable {n : ℕ} [NeZero n]

def clear (M : Matrix (Fin n) (Fin n) R) := M - Matrix.single 0 0 (M 0 0)

theorem clear_zero (M : Matrix (Fin n) (Fin n) R) : clear M 0 0 = 0 := by
  simp [clear]

theorem clear_map (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (clear M).map f = clear (M.map f) := by
  simp [clear,Matrix.map_sub,Matrix.map_single]

def fill (M : Matrix (Fin n) (Fin n) R) := M - Matrix.single 0 0 M.trace

theorem fill_trace (M : Matrix (Fin n) (Fin n) R) : (fill M).trace = 0 := by
  simp [fill,Matrix.trace_sub]

theorem clear_fill {M : Matrix (Fin n) (Fin n) R} (h : M 0 0 = 0) : clear (fill M) = M := by
  simp [fill,clear,h,← Matrix.single_neg]

theorem fill_clear {M : Matrix (Fin n) (Fin n) R} (h : M.trace = 0) : fill (clear M) = M := by
  simp [fill,clear,Matrix.trace_sub,h,← Matrix.single_neg]

def A (t : Fin 18 → R) := 1 + clear (tangent t).1
def B (t : Fin 18 → R) := 1 + clear (tangent t).2

theorem A_zero : A (0:Fin 18 → R) = 1 := by simp [A,clear,tangent]
theorem B_zero : B (0:Fin 18 → R) = 1 := by simp [B,clear,tangent]

theorem A_map (f : R →+* S) (t : Fin 18 → R) : (A t).map f = A (f ∘ t) := by
  simp [A,Matrix.map_add,clear_map,(tangent_map f t).1]

theorem B_map (f : R →+* S) (t : Fin 18 → R) : (B t).map f = B (f ∘ t) := by
  simp [B,Matrix.map_add,clear_map,(tangent_map f t).2]

theorem coordinates_injective {t u : Fin 18 → R} (ha : A t = A u) (hb : B t = B u) : t = u := by
  have hx := congrArg fill (add_left_cancel (show 1 + clear (tangent t).1 =
    1 + clear (tangent u).1 from ha))
  have hy := congrArg fill (add_left_cancel (show 1 + clear (tangent t).2 =
    1 + clear (tangent u).2 from hb))
  rw [fill_clear (tangent_trace t).1,fill_clear (tangent_trace u).1] at hx
  rw [fill_clear (tangent_trace t).2,fill_clear (tangent_trace u).2] at hy
  exact tangent_injective (Prod.ext hx hy)

theorem coordinates_surjective (M : Mat₂ R) (N : Mat R) (ha : M 0 0 = 1) (hb : N 0 0 = 1) :
    ∃ t : Fin 18 → R, A t = M ∧ B t = N := by
  obtain ⟨t,ht⟩ := chart_span (fill (M-1),fill (N-1)) (fill_trace _) (fill_trace _)
  have he : tangent t = (fill (M-1),fill (N-1)) := ht
  have hx : (M-1) 0 0 = 0 := by simp [ha]
  have hy : (N-1) 0 0 = 0 := by simp [hb]
  refine ⟨t,?_ ,?_⟩ <;> simp [A,B,he,clear_fill hx,clear_fill hy]

def Valid (t : Fin 18 → R) : Prop := IsUnit (A t).det ∧ IsUnit (B t).det

theorem valid_zero : Valid (0:Fin 18 → R) := by simp [Valid,A_zero,B_zero]

def pair (t : Fin 18 → R) (h : Valid t) : PairGL R :=
  (GeneralLinearGroup.mk'' (A t) h.1, GeneralLinearGroup.mk'' (B t) h.2)

theorem pair_normalized (t : Fin 18 → R) (h : Valid t) : Normalized (pair t h) := by
  change A t 0 0 = 1 ∧ B t 0 0 = 1
  simp [A,B,clear_zero]

theorem pair_zero : pair (0:Fin 18 → R) valid_zero = 1 := by
  exact Prod.ext (Units.ext A_zero) (Units.ext B_zero)

theorem pair_surjective {g : PairGL R} (hg : Normalized g) :
    ∃ (t : Fin 18 → R) (h : Valid t), pair t h = g := by
  obtain ⟨t,ha,hb⟩ := coordinates_surjective g.1.val g.2.val hg.1 hg.2
  have h : Valid t := by
    rw [Valid,ha,hb]
    exact ⟨(GeneralLinearGroup.det g.1).isUnit,(GeneralLinearGroup.det g.2).isUnit⟩
  exact ⟨t,h,Prod.ext (Units.ext ha) (Units.ext hb)⟩

theorem Valid.map (f : R →+* S) {t : Fin 18 → R} (h : Valid t) : Valid (f ∘ t) := by
  rw [Valid,← A_map,← B_map]
  change IsUnit (f.mapMatrix (A t)).det ∧ IsUnit (f.mapMatrix (B t)).det
  rw [← RingHom.map_det,← RingHom.map_det]
  exact ⟨h.1.map f,h.2.map f⟩

theorem pair_map (f : R →+* S) (t : Fin 18 → R) (h : Valid t) :
    mapPair f (pair t h) = pair (f ∘ t) (h.map f) :=
  Prod.ext (Units.ext (A_map f t)) (Units.ext (B_map f t))

def point (t : Fin 18 → R) (h : Valid t) : QuadricIntegralGroup.Quot R :=
  project (correct (pair t h))

theorem point_zero : point (0:Fin 18 → R) valid_zero = 1 := by
  have h : correct (1:PairGL R) = 1 := correct_kernel (1:Kernel R)
  rw [point,pair_zero,h,map_one]

theorem point_injective (t u : Fin 18 → R) (ht : Valid t) (hu : Valid u)
    (h : point t ht = point u hu) : t = u := by
  have he := normalized_injective (pair_normalized t ht) (pair_normalized u hu) h
  exact coordinates_injective (congrArg (fun g => g.1.val) he) (congrArg (fun g => g.2.val) he)

theorem point_coverage (g : Kernel R) (hx : IsUnit (x₀ g.val)) (hy : IsUnit (y₀ g.val)) :
    ∃ (t : Fin 18 → R) (h : Valid t), point t h = project g := by
  obtain ⟨p,hp,he⟩ := normalize g hx hy
  obtain ⟨t,hv,rfl⟩ := pair_surjective hp
  exact ⟨t,hv,he⟩

theorem reduce_point (f : R →+* S) (t : Fin 18 → R) (h : Valid t) :
    reduce f (point t h) = point (f ∘ t) (h.map f) := by
  rw [point,reduce_project,map_correct,pair_map]
  rfl

theorem reduce_eq (f : R →+* S) (t u : Fin 18 → R) (ht : Valid t) (hu : Valid u) :
    reduce f (point t ht) = reduce f (point u hu) ↔ f ∘ t = f ∘ u := by
  rw [reduce_point,reduce_point]
  refine ⟨fun h => point_injective _ _ _ _ h,fun h => ?_⟩
  congr 1

theorem reduce_one (f : R →+* S) (t : Fin 18 → R) (ht : Valid t) :
    reduce f (point t ht) = 1 ↔ f ∘ t = 0 := by
  have h : f ∘ (0 : Fin 18 → R) = 0 := funext fun _ => map_zero f
  simpa only [point_zero,map_one,h] using reduce_eq f t 0 ht valid_zero

theorem valid_of_reduce (f : R →+* S) (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (t : Fin 18 → R) (ht : f ∘ t = 0) : Valid t := by
  constructor
  · apply hf
    rw [RingHom.map_det]
    change IsUnit ((A t).map f).det
    rw [A_map,ht,A_zero,det_one]
    exact isUnit_one
  · apply hf
    rw [RingHom.map_det]
    change IsUnit ((B t).map f).det
    rw [B_map,ht,B_zero,det_one]
    exact isUnit_one

theorem near_coverage (f : R →+* S) (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (z : QuadricIntegralGroup.Quot R) (hz : reduce f z = 1) :
    ∃ (t : Fin 18 → R) (h : Valid t), f ∘ t = 0 ∧ point t h = z := by
  obtain ⟨g,rfl⟩ := project_surjective z
  have he : project (1:Kernel S) = project (mapKernel f g) := by
    rw [map_one]
    exact hz.symm
  obtain ⟨u,hu⟩ := project_eq.mp he
  rw [one_mul] at hu
  have hx : IsUnit (x₀ g.val) := by
    apply hf
    change IsUnit (x₀ (mapKernel f g).val)
    rw [hu]
    change IsUnit (x₀ (scalars u))
    rw [←one_mul (scalars u),x_scalar,normalized_one.1,one_mul]
    exact Units.isUnit _
  have hy : IsUnit (y₀ g.val) := by
    apply hf
    change IsUnit (y₀ (mapKernel f g).val)
    rw [hu]
    change IsUnit (y₀ (scalars u))
    rw [←one_mul (scalars u),y_scalar,normalized_one.2,one_mul]
    exact Units.isUnit _
  obtain ⟨t,h,ht⟩ := point_coverage g hx hy
  exact ⟨t,h,(reduce_one f t h).mp (by rw [ht,hz]),ht⟩

theorem gl_lift (f : R →+* S) (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (hs : Function.Surjective f) (m : ℕ) (g : GL (Fin m) S) :
    ∃ h : GL (Fin m) R, GeneralLinearGroup.map f h = g := by
  choose M hM using fun i j => hs (g.val i j)
  let A := Matrix.of M
  have ha : A.map f = g.val := Matrix.ext hM
  have hd : IsUnit A.det := by
    apply hf
    rw [RingHom.map_det]
    change IsUnit (A.map f).det
    rw [ha]
    exact (GeneralLinearGroup.det g).isUnit
  exact ⟨GeneralLinearGroup.mk'' A hd,Units.ext ha⟩

theorem reduce_surjective (f : R →+* S) (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (hs : Function.Surjective f) : Function.Surjective (reduce f) := by
  intro z
  obtain ⟨g,rfl⟩ := project_surjective z
  obtain ⟨u,hu⟩ := gl_lift f hf hs 2 g.val.1
  obtain ⟨w,hw⟩ := gl_lift f hf hs 4 g.val.2
  have he : mapPair f (u,w) = g.val := Prod.ext hu hw
  exact ⟨project (correct (u,w)),by rw [reduce_project,map_correct,he,correct_kernel]⟩

end SelmerRank.QuadricIntegralChart
