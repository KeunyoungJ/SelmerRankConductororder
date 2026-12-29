import SelmerRank.HigherArchWindow
import SelmerRank.IntegralBoxPacking
import SelmerRank.CuspAssignments

/-! Cusp contribution for integral points in the actual archimedean windows.
A single finite coordinate box is used for all group elements of a band. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal BigOperators
namespace SelmerRank.HigherSiegel
open QuarticPoint (WeilPGL2Input)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
variable {K : Type} [Field K] [NumberField K] {d r s : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, MeasurableSpace (G v)] {T : (Fin r → ℕ) → Arch G}

def support (D : CuspData) (R : Fin d → ℝ) : Set (Fin d → K) :=
  {x | Good D x ∧ ∀ i, x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K) ∧
    ‖mixedEmbedding K (x i)‖ ≤ R i}

theorem finite_support (D : CuspData) (R : Fin d → ℝ) (hR : ∀ i, 0 ≤ R i) :
    (support (K:=K) D R).Finite := by
  apply (Set.Finite.pi' (fun i => (integralArchBox_finite (R i) (hR i)).image
    (algebraMap (𝓞 K) K))).subset
  intro x hx i
  obtain ⟨y,_,hy⟩ := (FractionalIdeal.mem_coeIdeal _).mp (hx.2 i).1
  refine ⟨y,?_,hy⟩
  change ‖mixedEmbedding K (algebraMap (𝓞 K) K y)‖ ≤ _
  rw [hy]
  exact (hx.2 i).2

def Window (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion) (D : CuspData)
    (W : Set (Arch G)) (H t : ℝ) (g : Arch G) (x : Fin d → K) : Prop :=
  Good D x ∧ (∀ i, x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K)) ∧
    ∃ w ∈ W, ∃ f : Vectors K d, (∀ v i, ‖f v i‖ ≤ H * height K t) ∧
      embed x = action L g (action L w f)

def count (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion) (D : CuspData)
    (W : Set (Arch G)) (H t : ℝ) (g : Arch G) : ℝ≥0∞ :=
  ∑' x : Fin d → K, if Window L D W H t g x then 1 else 0

def deep (B : BandData (Arch G) T) (s : ℕ) (t ε : ℝ) :=
  ⋃ b : {b : Fin r → ℕ // large (spacing K s) (ε*t) b}, band B b.val

theorem count_bound (D : CuspData) (R : Fin d → ℝ) (hR : ∀ i, 0 ≤ R i)
    (p : (Fin d → K) → Prop) (hp : ∀ x, p x → x ∈ support D R) :
    (∑' x, if p x then (1:ℝ≥0∞) else 0) ≤ (finite_support (K:=K) D R hR).toFinset.card := by
  let S := (finite_support (K:=K) D R hR).toFinset
  rw [tsum_eq_sum (s:=S) (fun x hx => ite_eq_right (fun h => hx ((Set.Finite.mem_toFinset _).mpr (hp x h))))]
  refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ≥0∞)) fun x _ => ?_).trans_eq ?_
  · split <;> simp
  · simp [S]

theorem window_tail (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (B : BandData (Arch G) T) (D : CuspData) (hd : D.weights.length = d)
    (hr : 0 < r) (hs : 0 < s) (hD : D.TorusCompatible r s)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (W : Set (Arch G)) (H : ℝ) (hH : 0 < H)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ u, ∀ g ∈ band B u, ∀ w ∈ W, ∀ f : Vectors K d, ∀ A : ℝ,
      (∀ v i, ‖f v i‖ ≤ A) → ∀ v i, ‖action L g (action L w f) v i‖ ≤ weight K D s u i * (C*A))
    (μ : Measure (Arch G))
    (hv : ∃ V : ℝ, 0 ≤ V ∧ ∀ u, μ (band B u) ≤
      ENNReal.ofReal (V * Real.exp (-rootLog D s (radii (spacing K s) u)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ε : ℝ, 0 ≤ t → ε ≤ 1/10 →
      (∫⁻ g in deep B s t ε, count L D W H t g ∂μ) ≤
        ENNReal.ofReal (C * Real.exp (((d:ℝ)-ε)*t)) := by
  obtain ⟨V,hV,hv⟩ := hv
  obtain ⟨c,hc,hwin⟩ := window_bound L B D s W H hH hb
  let z := spacing K s
  have hz : 0 < z := spacing_pos (K:=K) s hs
  have hC : 0 ≤ constant K D c :=
    pow_nonneg (zero_le_one.trans (cuspCoordinateConstant_one_le c hc)) _
  refine ⟨V * constant K D c * errorConstant D r z c, ?_, fun t ε ht he => ?_⟩
  · have h : 0 < (r:ℝ) := by exact_mod_cast hr
    have he (a : ℝ) (ha : 0 < a) : 0 ≤ (1-Real.exp (-a))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))
    unfold errorConstant
    exact mul_nonneg (mul_nonneg hV hC) (add_nonneg (mul_nonneg h.le (pow_nonneg (he z hz) _))
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (he _ (by positivity)) _)))
  have hcard : D.coords.card = d := by simp [CuspData.coords,hd]
  rw [show (d:ℝ) = (D.coords.card:ℝ) by exact_mod_cast hcard.symm]
  refine tail_integral μ hr hs hD assign z t c ε V hz ht hc he hV
    (fun _ => (1 : IntegralContent K)) (fun _ => 1) (band B) _ hv fun u => ?_
  let R := fun i : Fin d => Real.exp
    ((cuspCoordinateLogSize D r s (radii z u) t i.val-c)/(Module.finrank ℚ K:ℝ))
  have hR (i : Fin d) : 0 ≤ R i := (Real.exp_pos _).le
  let S := (finite_support (K:=K) D R hR).toFinset
  have hS : ∀ x ∈ S, x ∈ support D R := fun _ hx => (Set.Finite.mem_toFinset _).mp hx
  refine ⟨S.image (coordinates D hd),pack D hd s z t c u S
    (fun x hx => (hS x hx).1) (fun x hx => (hS x hx).2), fun g hg => ?_⟩
  rw [Finset.card_image_of_injective _ (coordinates_inj D hd)]
  apply count_bound D R hR
  intro x hx
  obtain ⟨hx,hi,w,hw,f,hf,heq⟩ := hx
  exact ⟨hx,fun i => ⟨hi i,hwin t u g hg w hw f hf x heq i⟩⟩

theorem four_bands (hW : WeilPGL2Input K)
    (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (hu : ∀ x, unipotent (fourDual K) rootsFour x ∈ B.P) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ u, QuadricWeilBeta.gauge K (band B u) ≤
      ENNReal.ofReal (V * Real.exp (-rootLog cuspData4 4 (radii (spacing K 4) u))) := by
  let := QuadricWeilBeta.gauge_haar hW
  exact arch_bands 4 (by decide) (by decide) (fourDual K) rootsFour (QuadricWeilBeta.gauge K)
    cuspData4 (by decide) firstFour secondFour (fun u j => 4 * rowFour u j)
    firstFour_root secondFour_root sumFour (fun j hj i => cuspTorus4.2.2.2.1 j hj i.val (Finset.mem_range.mpr i.isLt))
    B.P B.C B.Ω B.M B.sub B.compact B.compactC B.compactM B.torus B.commutes B.bounded hu

theorem five_bands (hW : WeilPGL2Input K)
    (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (hu : ∀ x, unipotent (fiveDual K) rootsFive x ∈ B.P) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ u, PfaffianWeilBeta.gauge K (band B u) ≤
      ENNReal.ofReal (V * Real.exp (-rootLog cuspData5 5 (radii (spacing K 5) u))) := by
  let := PfaffianWeilBeta.gauge_haar hW
  exact arch_bands 5 (by decide) (by decide) (fiveDual K) rootsFive (PfaffianWeilBeta.gauge K)
    cuspData5 (by decide) firstFive secondFive (fun u j => 5 * rowFive u j)
    firstFive_root secondFive_root sumFive (fun j hj i => cuspTorus5.2.2.2.1 j hj i.val (Finset.mem_range.mpr i.isLt))
    B.P B.C B.Ω B.M B.sub B.compact B.compactC B.compactM B.torus B.commutes B.bounded hu

theorem tailFour (hW : WeilPGL2Input K)
    (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (hu : ∀ x, unipotent (fourDual K) rootsFour x ∈ B.P)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
      (∫⁻ g in deep B 4 (Real.log Z/24) ε,
        count actFour cuspData4 W H (Real.log Z/24) g ∂QuadricWeilBeta.gauge K) ≤
        ENNReal.ofReal (C * Z^(((20:ℝ)-ε)/24)) := by
  obtain ⟨C,hC,h⟩ := window_tail actFour B cuspData4 (by decide) (by decide) (by decide)
    cuspTorus4 cuspAssignment4 W H hH (boundFour B W hw) (QuadricWeilBeta.gauge K) (four_bands hW B hu)
  refine ⟨C,hC,fun Z ε hZ he => ?_⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hZ),
    show Real.log Z * (((20:ℝ)-ε)/24) = ((20:ℝ)-ε)*(Real.log Z/24) by ring]
  exact h _ ε (div_nonneg (Real.log_nonneg hZ) (by norm_num)) he

theorem tailFive (hW : WeilPGL2Input K)
    (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (hu : ∀ x, unipotent (fiveDual K) rootsFive x ∈ B.P)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 1 ≤ Z → ε ≤ 1/10 →
      (∫⁻ g in deep B 5 (Real.log Z/60) ε,
        count actFive cuspData5 W H (Real.log Z/60) g ∂PfaffianWeilBeta.gauge K) ≤
        ENNReal.ofReal (C * Z^(((50:ℝ)-ε)/60)) := by
  obtain ⟨C,hC,h⟩ := window_tail actFive B cuspData5 (by decide) (by decide) (by decide)
    cuspTorus5 cuspAssignment5 W H hH (boundFive B W hw) (PfaffianWeilBeta.gauge K) (five_bands hW B hu)
  refine ⟨C,hC,fun Z ε hZ he => ?_⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hZ),
    show Real.log Z * (((50:ℝ)-ε)/60) = ((50:ℝ)-ε)*(Real.log Z/60) by ring]
  exact h _ ε (div_nonneg (Real.log_nonneg hZ) (by norm_num)) he

end SelmerRank.HigherSiegel
