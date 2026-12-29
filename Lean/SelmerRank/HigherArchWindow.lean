import SelmerRank.HigherArchAction
import SelmerRank.HigherContragradient
import SelmerRank.QuadricExactOrderCusp
import SelmerRank.PfaffianExactOrderCusp

/-! The archimedean band bound for a compact window. The torus is placed
on the left after conjugating the compact parabolic factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Set Matrix NumberField.mixedEmbedding
open scoped Classical NumberField Pointwise BigOperators
namespace SelmerRank.HigherSiegel
open WeilPairAction
variable {K : Type} [Field K] [NumberField K] {d r s : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)]

abbrev Vectors (K : Type) [Field K] (d : ℕ) := ∀ v : InfinitePlace K, Fin d → v.Completion
abbrev Arch (G : InfinitePlace K → Type) := ∀ v, G v

def action (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion) (g : Arch G)
    (f : Vectors K d) : Vectors K d := fun v => L v (g v) *ᵥ f v

omit [NumberField K] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] in
theorem action_mul (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hm : ∀ v g h, L v (g*h) = L v g * L v h) (g h : Arch G) (f : Vectors K d) :
    action L (g*h) f = action L g (action L h f) := by
  funext v
  rw [action,Pi.mul_apply,hm,←mulVec_mulVec]
  rfl

omit [∀ v, Group (G v)] [∀ v, IsTopologicalGroup (G v)] in
theorem compact_bound (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hc : ∀ v, Continuous (L v)) (W : Set (Arch G)) (hw : IsCompact W) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ W, ∀ (f : Vectors K d) (A : ℝ), (∀ v i, ‖f v i‖ ≤ A) →
      ∀ v i, ‖action L g f v i‖ ≤ C*A := by
  let M := fun (g : Arch G) (v : InfinitePlace K) (i j : Fin d) => L v (g v) i j
  have hM : Continuous M := by
    apply continuous_pi
    intro v
    exact (hc v).comp (continuous_apply v)
  obtain ⟨B,hB⟩ := hw.exists_bound_of_continuousOn hM.continuousOn
  let R := max 1 B
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨((d:ℝ)+1)*R,by positivity,fun g hg f A ha v i => ?_⟩
  have ha₀ : 0 ≤ A := le_trans (norm_nonneg _) (ha v i)
  change ‖∑ j, M g v i j * f v j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have he : ∑ j, ‖M g v i j * f v j‖ ≤ ∑ _j : Fin d, R*A := by
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    refine mul_le_mul ?_ (ha v j) (norm_nonneg _) hR.le
    exact (norm_le_pi_norm (M g v i) j).trans ((norm_le_pi_norm (M g v) i).trans
      ((norm_le_pi_norm (M g) v).trans ((hB g hg).trans (le_max_right _ _))))
  refine he.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [mul_nonneg hR.le ha₀]

def height (K : Type) [Field K] [NumberField K] (t : ℝ) :=
  Real.exp (t/(Module.finrank ℚ K:ℝ))

def weight (K : Type) [Field K] [NumberField K] (D : CuspData) (s : ℕ) (u : Fin r → ℕ) (i : Fin d) :=
  Real.exp (logWeight r s (cuspLogCoordinates (radii (spacing K s) u))
    (D.weights.getD i.val []) / (Module.finrank ℚ K:ℝ))

theorem band_bound (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hm : ∀ v g h, L v (g*h) = L v g * L v h) (hc : ∀ v, Continuous (L v))
    {T : (Fin r → ℕ) → Arch G} (B : BandData (Arch G) T) (D : CuspData) (s : ℕ)
    (ht : ∀ u (f : Vectors K d) v i, ‖action L (T u) f v i‖ = weight (K:=K) D s u i * ‖f v i‖)
    (W : Set (Arch G)) (hw : IsCompact W) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ∀ g ∈ band B u, ∀ w ∈ W, ∀ f : Vectors K d, ∀ A : ℝ,
      (∀ v i, ‖f v i‖ ≤ A) → ∀ v i, ‖action L g (action L w f) v i‖ ≤
        weight (K:=K) D s u i * (C*A) := by
  obtain ⟨C,hC,h⟩ := compact_bound L hc _ ((B.compactM.mul B.compactC).mul hw)
  refine ⟨C,hC,fun u g hg w hw' f A ha v i => ?_⟩
  obtain ⟨g₀,hg₀,k,hk,rfl⟩ := mem_siegelBand.mp hg
  have hx : (T u)⁻¹ * g₀ * T u * k * w ∈ B.M * (B.C : Set (Arch G)) * W :=
    ⟨_,⟨_,B.bounded u g₀ hg₀,k,hk,rfl⟩,w,hw',rfl⟩
  rw [←action_mul L hm,show g₀ * T u * k * w = T u * ((T u)⁻¹ * g₀ * T u * k * w) by group,
    action_mul L hm,ht]
  exact mul_le_mul_of_nonneg_left (h _ hx f A ha v i) (Real.exp_pos _).le

variable {N H : Type} [Group N] [Group H] {m n k : ℕ}

theorem matrix_mul {F : Type} [Field F] (C : Chart F N H m n k d)
    (L : Mat m F → Mat n F → Matrix (Fin d) (Fin d) F)
    (hL : ∀ s t x, L s t *ᵥ x = C.transform x s t) (g h : H) :
    matrix C (g*h) = matrix C g * matrix C h := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [←mulVec_mulVec,matrix_act C L hL,matrix_act C L hL,matrix_act C L hL,C.act_mul]

local instance ch (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

def actFour (v : InfinitePlace K) := matrix (four v.Completion)
def actFive (v : InfinitePlace K) := matrix (five v.Completion)

omit [NumberField K] in
theorem mulFour (v : InfinitePlace K) (g h : QuadricWeilGroup.GroupFour v.Completion) :
    actFour v (g*h) = actFour v g * actFour v h :=
  matrix_mul (four v.Completion) quadricActionMatrix (fun s t x => quadricActionMatrix_field x s t) g h

theorem mulFive (v : InfinitePlace K) (g h : PfaffianWeilGroup.GroupFive v.Completion) :
    actFive v (g*h) = actFive v g * actFive v h :=
  matrix_mul (five v.Completion) pfaffianActionMatrix (fun s t x => pfaffianActionMatrix_field x s t) g h

theorem boundFour (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ∀ g ∈ band B u, ∀ w ∈ W, ∀ f : Vectors K 20, ∀ A : ℝ,
      (∀ v i, ‖f v i‖ ≤ A) → ∀ v i, ‖action actFour g (action actFour w f) v i‖ ≤
        weight K cuspData4 4 u i * (C*A) := by
  refine band_bound actFour mulFour (fun _ => four_matrix) B cuspData4 4 ?_ W hw
  intro u f v i
  rw [action,actFour,matrix_act _ quadricActionMatrix (fun s t x => quadricActionMatrix_field x s t)]
  exact norm_four u v (f v) i

theorem boundFive (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ∀ g ∈ band B u, ∀ w ∈ W, ∀ f : Vectors K 50, ∀ A : ℝ,
      (∀ v i, ‖f v i‖ ≤ A) → ∀ v i, ‖action actFive g (action actFive w f) v i‖ ≤
        weight K cuspData5 5 u i * (C*A) := by
  refine band_bound actFive mulFive (fun _ => five_matrix) B cuspData5 5 ?_ W hw
  intro u f v i
  rw [action,actFive,matrix_act _ pfaffianActionMatrix (fun s t x => pfaffianActionMatrix_field x s t)]
  exact norm_five u v (f v) i

def embed (x : Fin d → K) : Vectors K d := fun v i => algebraMap K v.Completion (x i)

theorem norm_mixed (x : K) (A : ℝ) (h : ∀ v : InfinitePlace K, ‖algebraMap K v.Completion x‖ ≤ A) :
    ‖mixedEmbedding K x‖ ≤ A := by
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [←QuarticPoint.archCompletionOfMixed_norm,QuarticPoint.archCompletionOfMixed_rational]
  exact h v

theorem scaled_bound (D : CuspData) (s : ℕ) (u : Fin r → ℕ) (t c A : ℝ) (hA : 0 < A)
    (hc : (Module.finrank ℚ K:ℝ) * Real.log A ≤ -c) (i : Fin d) :
    weight K D s u i * (A * height K t) ≤
      Real.exp ((cuspCoordinateLogSize D r s (radii (spacing K s) u) t i.val-c)/(Module.finrank ℚ K:ℝ)) := by
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unfold weight height cuspCoordinateLogSize
  rw [←Real.exp_log hA,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  rw [sub_div,add_div]
  have ha : Real.log A ≤ -c/(Module.finrank ℚ K:ℝ) := by
    rw [le_div_iff₀ hn,mul_comm]
    exact hc
  rw [neg_div] at ha
  linarith

omit [∀ v, IsTopologicalGroup (G v)] in
theorem window_bound (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    {T : (Fin r → ℕ) → Arch G} (B : BandData (Arch G) T) (D : CuspData) (s : ℕ)
    (W : Set (Arch G)) (H : ℝ) (hH : 0 < H)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ u, ∀ g ∈ band B u, ∀ w ∈ W, ∀ f : Vectors K d, ∀ A : ℝ,
      (∀ v i, ‖f v i‖ ≤ A) → ∀ v i, ‖action L g (action L w f) v i‖ ≤ weight K D s u i * (C*A)) :
    ∃ c : ℝ, c ≤ 0 ∧ ∀ t u, ∀ g ∈ band B u, ∀ w ∈ W, ∀ f : Vectors K d,
      (∀ v i, ‖f v i‖ ≤ H * height K t) → ∀ x : Fin d → K, embed x = action L g (action L w f) →
      ∀ i : Fin d, ‖mixedEmbedding K (x i)‖ ≤
        Real.exp ((cuspCoordinateLogSize D r s (radii (spacing K s) u) t i.val-c)/(Module.finrank ℚ K:ℝ)) := by
  obtain ⟨C,hC,h⟩ := hb
  let a := (Module.finrank ℚ K:ℝ)*Real.log (C*H)
  refine ⟨-max a 0,neg_nonpos.mpr (le_max_right _ _),fun t u g hg w hw f hf x hx i => ?_⟩
  apply norm_mixed
  intro v
  change ‖embed x v i‖ ≤ _
  rw [hx]
  refine (h u g hg w hw f _ hf v i).trans ?_
  rw [←mul_assoc C]
  exact scaled_bound D s u t _ (C*H) (mul_pos hC hH) (by rw [neg_neg]; exact le_max_left _ _) i

def Good (D : CuspData) (x : Fin d → K) : Prop :=
  ∀ U : Finset ℕ, (∀ i : Fin d, i.val ∈ U → x i = 0) → ∀ b ∈ D.forbidden, ¬ b ⊆ U

omit [NumberField K] in
theorem good_four (x : Fin 20 → K) (h : ∀ U : Finset ℕ, (∀ i ∈ U, quadricModelCoeff x i = 0) →
    ∀ b ∈ cuspData4.forbidden, ¬ b ⊆ U) : Good cuspData4 x := by
  intro U hz
  apply h
  intro i hi
  unfold quadricModelCoeff
  split
  · exact hz _ hi
  · rfl

omit [NumberField K] in
theorem good_five (x : Fin 50 → K)
    (h : ∀ k : Fin 13, ¬ PfaffianForbiddenPattern (pfaffianCoordinateModel x) k) :
    Good cuspData5 x := by
  intro U hz b hb hsub
  let V := U ∩ Finset.range 50
  have he : b ⊆ V := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨hsub hi,by
      have h₁ : ∀ a ∈ cuspData5.forbidden, a ⊆ Finset.range 50 := by decide
      exact h₁ b hb hi⟩
  apply pfaffian_zeroDownset_avoids_table _ h V _ b hb he
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hj
  exact (pfaffianCoordinateModel_coeff x ⟨j,Finset.mem_range.mp h₂⟩).trans (hz _ h₁)

def index (D : CuspData) (hd : D.weights.length = d) (i : D.coords) : Fin d :=
  ⟨i.val,hd ▸ Finset.mem_range.mp i.property⟩

def coordinates (D : CuspData) (hd : D.weights.length = d) (x : Fin d → K) : CuspVector D K :=
  fun i => x (index D hd i)

omit [Field K] [NumberField K] in
theorem coordinates_inj (D : CuspData) (hd : D.weights.length = d) :
    Function.Injective (coordinates (K:=K) D hd) := by
  intro x y e
  funext i
  exact congrFun e ⟨i.val,Finset.mem_range.mpr (hd.symm ▸ i.isLt)⟩

theorem pack (D : CuspData) (hd : D.weights.length = d) (s : ℕ) (z t c : ℝ) (u : Fin r → ℕ)
    (S : Finset (Fin d → K)) (hgood : ∀ x ∈ S, Good D x)
    (hbox : ∀ x ∈ S, ∀ i : Fin d, x i ∈ ((1 : IntegralContent K).val : NFFractionalIdeal K) ∧
      ‖mixedEmbedding K (x i)‖ ≤
        Real.exp ((cuspCoordinateLogSize D r s (radii z u) t i.val-c)/(Module.finrank ℚ K:ℝ))) :
    Valid D r s (radii z u) t c (fun _ => 1) (fun _ => 1) (S.image (coordinates D hd)) := by
  constructor
  · intro x hx i
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
    simp only [Units.val_one,one_mul]
    exact hbox f hf (index D hd i)
  · intro x hx U hz
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
    exact hgood f hf U fun i hi => hz ⟨i.val,Finset.mem_range.mpr (hd.symm ▸ i.isLt)⟩ hi

end SelmerRank.HigherSiegel
