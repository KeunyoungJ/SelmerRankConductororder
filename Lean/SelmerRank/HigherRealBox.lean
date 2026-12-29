import SelmerRank.HigherCoreRecord
import SelmerRank.HigherWeilLattice

/-! Bounds for the full real archimedean image, including points
which do not lie in the rational lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField Set Matrix
open scoped Classical NumberField Pointwise
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] {d r s : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] {T : (Fin r → ℕ) → Arch G}
    {I : Type} [Fintype I]

theorem vector_box (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hm : ∀ v g h, L v (g*h) = L v g * L v h) (hc : ∀ v, Continuous (L v))
    (B : BandData (Arch G) T) (D : CuspData) (hd : D.weights.length = d)
    (hD : D.WeightBound r s 5) (hs : 0 < s) (δ : I → Arch G)
    (W : Set (Arch G)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (ht : ∀ u (f : Vectors K d) v i,
      ‖action L (T u) f v i‖ = weight K D s u i * ‖f v i‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t b : ℝ, 0 ≤ b → ∀ g ∈ core B δ (spacing K s) b,
      ∀ w ∈ W, ∀ f : Vectors K d, (∀ v i, ‖f v i‖ ≤ H * height K t) →
        ∀ v i, ‖action L g (action L w f) v i‖ ≤ C * height K (t+5*b) := by
  obtain ⟨C,hC,hb⟩ := band_bound L hm hc B D s ht W hw
  obtain ⟨A,hA,hδ⟩ := compact_bound L hc (range δ) (Set.finite_range δ).isCompact
  refine ⟨A*(C*H),by positivity,fun t b hb' g hg w hw' f hf v i => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hg
  obtain ⟨u,hu⟩ := mem_iUnion.mp hj
  obtain ⟨g,hband,rfl⟩ := Set.mem_smul_set.mp hu
  rw [show δ j • g = δ j * g from rfl,action_mul L hm]
  have hh (v : InfinitePlace K) (i : Fin d) :
      ‖action L g (action L w f) v i‖ ≤ (C*H) * height K (t+5*b) := by
    refine (hb u.val g hband w hw' f _ hf v i).trans ?_
    have hwt := truncated_weight D hd hD hs _ _ (spacing_pos (K:=K) s hs) hb' u.val u.property i
    have he' : weight K D s u.val i ≤ height K (5*b) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hwt (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_right he' (mul_nonneg hC.le
      (mul_nonneg hH.le (Real.exp_pos _).le))).trans_eq ?_
    unfold height
    rw [add_div,Real.exp_add]
    ring
  rw [mul_assoc A]
  exact hδ _ (mem_range_self j) _ _ hh v i

local instance boxChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

theorem vector_boxFour (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (δ : I → QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∀ g ∈ core B δ (spacing K 4) (ε*(Real.log Z/24)),
      ∀ w ∈ W, ∀ f : Vectors K 20, (∀ v i, ‖f v i‖ ≤ H * height K (Real.log Z/24)) →
        ∀ v i, ‖action actFour g (action actFour w f) v i‖ ≤
          C * Z^((1+5*ε)/(24*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨C,hC,h⟩ := vector_box actFour mulFour (fun _ => four_matrix) B cuspData4
    (by decide) cuspWeight4 (by decide) δ W hw H hH (by
      intro u f v i
      rw [action,actFour,matrix_act _ quadricActionMatrix (fun s t x => quadricActionMatrix_field x s t)]
      exact norm_four u v (f v) i)
  refine ⟨C,hC,fun Z ε hZ he g hg w hw' f hf v i => ?_⟩
  have h₁ := h (Real.log Z/24) _ (mul_nonneg he (div_nonneg (Real.log_nonneg hZ) (by norm_num)))
    g hg w hw' f hf v i
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hZ),
    show Real.log Z * ((1+5*ε)/(24*(Module.finrank ℚ K:ℝ))) =
      (Real.log Z/24+5*(ε*(Real.log Z/24)))/(Module.finrank ℚ K:ℝ) by ring]
  exact h₁

theorem vector_boxFive (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (δ : I → PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∀ g ∈ core B δ (spacing K 5) (ε*(Real.log Z/60)),
      ∀ w ∈ W, ∀ f : Vectors K 50, (∀ v i, ‖f v i‖ ≤ H * height K (Real.log Z/60)) →
        ∀ v i, ‖action actFive g (action actFive w f) v i‖ ≤
          C * Z^((1+5*ε)/(60*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨C,hC,h⟩ := vector_box actFive mulFive (fun _ => five_matrix) B cuspData5
    (by decide) cuspWeight5 (by decide) δ W hw H hH (by
      intro u f v i
      rw [action,actFive,matrix_act _ pfaffianActionMatrix (fun s t x => pfaffianActionMatrix_field x s t)]
      exact norm_five u v (f v) i)
  refine ⟨C,hC,fun Z ε hZ he g hg w hw' f hf v i => ?_⟩
  have h₁ := h (Real.log Z/60) _ (mul_nonneg he (div_nonneg (Real.log_nonneg hZ) (by norm_num)))
    g hg w hw' f hf v i
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hZ),
    show Real.log Z * ((1+5*ε)/(60*(Module.finrank ℚ K:ℝ))) =
      (Real.log Z/60+5*(ε*(Real.log Z/60)))/(Module.finrank ℚ K:ℝ) by ring]
  exact h₁


open HigherWeilLattice NumberField.mixedEmbedding

theorem tuple_bound (x : Vectors K d) (R : ℝ) (hR : 0 ≤ R) (h : ∀ v i, ‖x v i‖ ≤ R) :
    ‖(tupleEquiv d K).symm x‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [←QuarticPoint.archCompletionOfMixed_norm]
  exact le_trans (le_of_eq (congrArg norm (congrFun (congrFun ((tupleEquiv d K).apply_symm_apply x) v) i))) (h v i)

theorem real_coord_bound (x : Vectors K d) (R : ℝ) (hR : 0 ≤ R) (h : ∀ v i, ‖x v i‖ ≤ R) :
    ∀ j, |coords d K ((tupleEquiv d K).symm x) j| ≤ ‖(coords d K).toContinuousLinearMap‖ * R := by
  intro j
  rw [←Real.norm_eq_abs]
  exact (norm_le_pi_norm _ j).trans (((coords d K).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (tuple_bound x R hR h) (norm_nonneg _)))


open HigherRecord

def vectorCoords (x : Vectors K d) : Index d K → ℝ := coords d K ((tupleEquiv d K).symm x)

theorem coords_bound (x : Vectors K d) (C Z ε : ℝ) (hC : 0 < C) (hZ : 1 ≤ Z)
    (e : ℕ) (h : ∀ v i, ‖x v i‖ ≤ C * Z^(boxExponent e (Module.finrank ℚ K) ε)) :
    ∀ j, |vectorCoords x j| ≤ max 1 (‖(coords d K).toContinuousLinearMap‖ * C) *
      Z^(boxExponent e (Module.finrank ℚ K) ε) := by
  have hZ' := zero_lt_one.trans_le hZ
  intro j
  refine (real_coord_bound x _ (by positivity) h j).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem real_box_four (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (δ : I → QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (H : ℝ) (hH : 0 < H) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∀ g ∈ core B δ (spacing K 4) (ε*(Real.log Z/24)),
      ∀ w ∈ W, ∀ f : Vectors K 20, (∀ v i, ‖f v i‖ ≤ H * height K (Real.log Z/24)) →
        ∀ j, |vectorCoords (action actFour g (action actFour w f)) j| ≤
          R * Z^(boxExponent 24 (Module.finrank ℚ K) ε) := by
  obtain ⟨C,hC,h⟩ := vector_boxFour B δ W hw H hH
  exact ⟨_,le_max_left _ _,fun Z ε hz he g hg w hw' f hf =>
    coords_bound _ C Z ε hC hz 24 (h Z ε hz he g hg w hw' f hf)⟩

theorem real_box_five (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (δ : I → PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (H : ℝ) (hH : 0 < H) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∀ g ∈ core B δ (spacing K 5) (ε*(Real.log Z/60)),
      ∀ w ∈ W, ∀ f : Vectors K 50, (∀ v i, ‖f v i‖ ≤ H * height K (Real.log Z/60)) →
        ∀ j, |vectorCoords (action actFive g (action actFive w f)) j| ≤
          R * Z^(boxExponent 60 (Module.finrank ℚ K) ε) := by
  obtain ⟨C,hC,h⟩ := vector_boxFive B δ W hw H hH
  exact ⟨_,le_max_left _ _,fun Z ε hz he g hg w hw' f hf =>
    coords_bound _ C Z ε hC hz 60 (h Z ε hz he g hg w hw' f hf)⟩

end SelmerRank.HigherSiegel
