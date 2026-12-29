import SelmerRank.LocalVectorResidue

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localVectorHaar_translate (n : ℕ) (a : Fin n → LocalIntegers v) :
    Measure.map (fun x => a+x) (localVectorHaar v n) = localVectorHaar v n := by
  symm
  unfold localVectorHaar
  apply Measure.pi_eq
  intro S hS
  have hm : Measurable (fun x : Fin n → LocalIntegers v => a+x) := by
    exact Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) fun i _ => hS i)]
  have he : (fun x : Fin n → LocalIntegers v => a+x) ⁻¹' Set.pi univ S =
      Set.pi univ (fun i => (fun x => a i+x) ⁻¹' S i) := by
    ext x
    simp
  rw [he,Measure.pi_pi]
  congr 1
  funext i
  exact measure_preimage_add (localHaar v) (a i) (S i)

/-- The shear adding a prescribed integral vector times the first
coordinate preserves product Haar measure. -/
theorem localVectorHaar_shear (n : ℕ) (a : Fin n → LocalIntegers v) :
    MeasurePreserving (fun z : LocalIntegers v × (Fin n → LocalIntegers v) =>
      (z.1, fun i => z.1*a i+z.2 i))
      ((localHaar v).prod (localVectorHaar v n))
      ((localHaar v).prod (localVectorHaar v n)) := by
  refine (MeasurePreserving.id (localHaar v)).skew_product
    (g:=fun (t : LocalIntegers v) (y : Fin n → LocalIntegers v) i => t*a i+y i) ?_ ?_
  · apply Measurable.of_eval
    intro i
    exact (measurable_fst.mul_const (a i)).add ((measurable_pi_apply i).comp measurable_snd)
  · exact Filter.Eventually.of_forall fun t => localVectorHaar_translate v n (fun i => t*a i)

/-- Bound the Haar measure by the supremum of one-dimensional slices
after an integral linear shear of determinant one. -/
theorem localVectorHaar_insertNth_bound (n : ℕ) (i : Fin (n+1)) (a : Fin n → LocalIntegers v)
    (S : Set (Fin (n+1) → LocalIntegers v)) (hS : MeasurableSet S) (B : ℝ) (hB : 0 ≤ B)
    (hline : ∀ y : Fin n → LocalIntegers v,
      (localHaar v).real {t | i.insertNth (α:=fun _ => LocalIntegers v) t (fun j => t*a j+y j) ∈ S} ≤ B) :
    (localVectorHaar v (n+1)).real S ≤ B := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => LocalIntegers v) i).symm
  have he : MeasurePreserving e ((localHaar v).prod (localVectorHaar v n))
      (localVectorHaar v (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => localHaar v) i).symm
  let F := fun z : LocalIntegers v × (Fin n → LocalIntegers v) =>
    i.insertNth (α:=fun _ => LocalIntegers v) z.1 (fun j => z.1*a j+z.2 j)
  have hF : MeasurePreserving F ((localHaar v).prod (localVectorHaar v n))
      (localVectorHaar v (n+1)) := by
    exact he.comp (localVectorHaar_shear v n a)
  have hset := hS.preimage hF.measurable
  rw [← hF.map_eq,Measure.real_def,Measure.map_apply hF.measurable hS,
    Measure.prod_apply_symm hset]
  have hbound : (fun y : Fin n → LocalIntegers v =>
      localHaar v ((fun t : LocalIntegers v => (t,y)) ⁻¹' (F ⁻¹' S))) ≤
      fun _ => ENNReal.ofReal B := by
    intro y
    have hh := hline y
    change (localHaar v).real ((fun t : LocalIntegers v => (t,y)) ⁻¹' (F ⁻¹' S)) ≤ B at hh
    change localHaar v ((fun t : LocalIntegers v => (t,y)) ⁻¹' (F ⁻¹' S)) ≤ ENNReal.ofReal B
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hh
  refine (ENNReal.toReal_mono (by simp) (lintegral_mono hbound)).trans ?_
  simp [hB]

theorem localVectorHaar_line_bound (n : ℕ) (a : Fin n → LocalIntegers v)
    (S : Set (Fin (n+1) → LocalIntegers v)) (hS : MeasurableSet S) (B : ℝ) (hB : 0 ≤ B)
    (hline : ∀ y : Fin n → LocalIntegers v,
      (localHaar v).real {t | Fin.cons (α:=fun _ => LocalIntegers v) t (fun i => t*a i+y i) ∈ S} ≤ B) :
    (localVectorHaar v (n+1)).real S ≤ B := by
  apply localVectorHaar_insertNth_bound v n 0 a S hS B hB
  intro y
  have he (t : LocalIntegers v) :
      (0:Fin (n+1)).insertNth (α:=fun _ => LocalIntegers v) t (fun i => t*a i+y i) =
      Fin.cons (α:=fun _ => LocalIntegers v) t (fun i => t*a i+y i) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  simp_rw [he]
  exact hline y

end SelmerRank
