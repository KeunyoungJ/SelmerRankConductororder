import SelmerRank.HigherWindowActual

/-! A uniform coordinate bound on the truncated region. The
weight-table bound is used before taking the field-degree root. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField Set Matrix
open scoped Classical NumberField Pointwise

namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] {d r s : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
   {T : (Fin r → ℕ) → Arch G}

theorem truncated_weight (D : CuspData) (hd : D.weights.length = d)
    (hD : D.WeightBound r s 5) (hs : 0 < s) (z b : ℝ) (hz : 0 < z) (hb : 0 ≤ b)
    (u : Fin r → ℕ) (hu : ¬ large z b u) (i : Fin d) :
    logWeight r s (cuspLogCoordinates (radii z u)) (D.weights.getD i.val []) ≤ 5*b := by
  have h (k : ℕ) (hk : k ∈ Finset.range r) :
      |cuspLogCoordinates (radii z u) k| ≤ b := by
    rw [cuspLogCoordinates,dite_eq_left (Finset.mem_range.mp hk),radii,Real.log_exp,
      abs_of_nonneg (mul_nonneg hz.le (Nat.cast_nonneg _))]
    exact le_of_not_gt (fun h => hu ⟨⟨k,Finset.mem_range.mp hk⟩,h⟩)
  have hi : i.val ∈ D.coords := Finset.mem_range.mpr (hd.symm ▸ i.isLt)
  exact (le_abs_self _).trans (by simpa using D.logWeight_abs_le hD hs _ b h hb i.val hi)

theorem truncated_box (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (B : BandData (Arch G) T) (D : CuspData) (hd : D.weights.length = d)
    (hD : D.WeightBound r s 5) (hs : 0 < s)
    (W : Set (Arch G)) (H : ℝ) (hH : 0 < H)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ u, ∀ g ∈ band B u, ∀ w ∈ W, ∀ f : Vectors K d, ∀ A : ℝ,
      (∀ v i, ‖f v i‖ ≤ A) → ∀ v i, ‖action L g (action L w f) v i‖ ≤ weight K D s u i * (C*A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t b : ℝ, 0 ≤ b → ∀ u, ¬ large (spacing K s) b u →
      ∀ g ∈ band B u, ∀ x : Fin d → K, Translate L W H t g x →
        ∀ i, ‖mixedEmbedding K (x i)‖ ≤ C * height K (t+5*b) := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C*H,mul_pos hC hH,fun t b hb' u hu g hg x hx i => ?_⟩
  obtain ⟨w,hw,f,hf,he⟩ := hx
  apply norm_mixed
  intro v
  change ‖embed x v i‖ ≤ _
  rw [he]
  refine (hb u g hg w hw f _ hf v i).trans ?_
  have ht := truncated_weight D hd hD hs _ _ (spacing_pos (K:=K) s hs) hb' u hu i
  have hw' : weight K D s u i ≤ height K (5*b) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_right hw' (mul_nonneg hC.le (mul_nonneg hH.le
    (Real.exp_pos _).le))).trans_eq ?_
  unfold height
  rw [add_div,Real.exp_add]
  ring

variable [∀ v, IsTopologicalGroup (G v)] {I : Type} [Fintype I]

theorem core_box (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hm : ∀ v g h, L v (g*h) = L v g * L v h) (hc : ∀ v, Continuous (L v))
    (B : BandData (Arch G) T) (D : CuspData) (hd : D.weights.length = d)
    (hD : D.WeightBound r s 5) (hs : 0 < s) (δ : I → Arch G)
    (W : Set (Arch G)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H)
    (ht : ∀ u (f : Vectors K d) v i,
      ‖action L (T u) f v i‖ = weight K D s u i * ‖f v i‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t b : ℝ, 0 ≤ b → ∀ g ∈ core B δ (spacing K s) b,
      ∀ x : Fin d → K, Translate L W H t g x →
        ∀ i, ‖mixedEmbedding K (x i)‖ ≤ C * height K (t+5*b) := by
  obtain ⟨C,hC,hb⟩ := band_bound L hm hc B D s ht W hw
  obtain ⟨A,hA,hδ⟩ := compact_bound L hc (range δ) (Set.finite_range δ).isCompact
  refine ⟨A*(C*H),by positivity,fun t b hb' g hg x hx i => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hg
  obtain ⟨u,hu⟩ := mem_iUnion.mp hj
  obtain ⟨g,hband,rfl⟩ := Set.mem_smul_set.mp hu
  obtain ⟨w,hw',f,hf,he⟩ := hx
  apply norm_mixed
  intro v
  change ‖embed x v i‖ ≤ _
  rw [he,show δ j • g = δ j * g from rfl,action_mul L hm]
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

local instance bodyCh (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

theorem core_boxFour (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (δ : I → QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∀ g ∈ core B δ (spacing K 4) (ε*(Real.log Z/24)),
      ∀ x : Fin 20 → K, Translate actFour W H (Real.log Z/24) g x →
        ∀ i, ‖mixedEmbedding K (x i)‖ ≤
          C * Z^((1+5*ε)/(24*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨C,hC,h⟩ := core_box actFour mulFour (fun _ => four_matrix) B cuspData4
    (by decide) cuspWeight4 (by decide) δ W hw H hH (by
      intro u f v i
      rw [action,actFour,matrix_act _ quadricActionMatrix (fun s t x => quadricActionMatrix_field x s t)]
      exact norm_four u v (f v) i)
  refine ⟨C,hC,fun Z ε hZ he g hg x hx i => ?_⟩
  have h₁ := h (Real.log Z/24) _ (mul_nonneg he (div_nonneg (Real.log_nonneg hZ) (by norm_num)))
    g hg x hx i
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hZ),
    show Real.log Z * ((1+5*ε)/(24*(Module.finrank ℚ K:ℝ))) =
      (Real.log Z/24+5*(ε*(Real.log Z/24)))/(Module.finrank ℚ K:ℝ) by ring]
  exact h₁

theorem core_boxFive (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (δ : I → PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      ∀ g ∈ core B δ (spacing K 5) (ε*(Real.log Z/60)),
      ∀ x : Fin 50 → K, Translate actFive W H (Real.log Z/60) g x →
        ∀ i, ‖mixedEmbedding K (x i)‖ ≤
          C * Z^((1+5*ε)/(60*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨C,hC,h⟩ := core_box actFive mulFive (fun _ => five_matrix) B cuspData5
    (by decide) cuspWeight5 (by decide) δ W hw H hH (by
      intro u f v i
      rw [action,actFive,matrix_act _ pfaffianActionMatrix (fun s t x => pfaffianActionMatrix_field x s t)]
      exact norm_five u v (f v) i)
  refine ⟨C,hC,fun Z ε hZ he g hg x hx i => ?_⟩
  have h₁ := h (Real.log Z/60) _ (mul_nonneg he (div_nonneg (Real.log_nonneg hZ) (by norm_num)))
    g hg x hx i
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hZ),
    show Real.log Z * ((1+5*ε)/(60*(Module.finrank ℚ K:ℝ))) =
      (Real.log Z/60+5*(ε*(Real.log Z/60)))/(Module.finrank ℚ K:ℝ) by ring]
  exact h₁

end SelmerRank.HigherSiegel
