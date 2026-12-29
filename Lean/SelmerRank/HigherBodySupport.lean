import SelmerRank.HigherBodyBox

/-! The finite set of possible twisted lattice points on a compact
body follows from the cleared integral box, uniformly over the band. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem finite_cleared (a : K) (ha : a ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    {x : Fin d → K | Cleared a x ∧ ∀ i, ‖mixedEmbedding K (x i)‖ ≤ R}.Finite := by
  let T := fun (_ : Fin d) => algebraMap (𝓞 K) K ''
    integralArchBox (K:=K) (‖mixedEmbedding K a‖*R)
  have ht : {x : Fin d → K | ∀ i, x i ∈ T i}.Finite := Set.Finite.pi' (fun _ : Fin d =>
    (integralArchBox_finite (K:=K) (‖mixedEmbedding K a‖*R) (mul_nonneg (norm_nonneg _) hR)).image (algebraMap (𝓞 K) K))
  apply (ht.preimage (f:=fun x : Fin d → K => a • x) (fun x _ y _ he => by
    funext i
    exact mul_left_cancel₀ ha (congrFun he i))).subset
  intro x hx i
  obtain ⟨y,_,hy⟩ := (FractionalIdeal.mem_coeIdeal _).mp (hx.1 i)
  refine ⟨y,?_,hy⟩
  change ‖mixedEmbedding K (algebraMap (𝓞 K) K y)‖ ≤ _
  rw [hy,map_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hx.2 i) (norm_nonneg _))

attribute [local instance] QuadricAdelicAction.adelicAction PfaffianAdelicAction.adelicAction
open WeilPairAdmissible

theorem supportFour (q : QuadricWeilBeta.Class K)
    (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    {I : Type} [Fintype I] (δ : I → QuadricWeilBeta.Arch K)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      {x : Fin 20 → K | integral (QuadricWeilBeta.beta q • model x) ∧
        ∀ i, ‖mixedEmbedding K (x i)‖ ≤ C * Z^((1+5*ε)/(24*(Module.finrank ℚ K:ℝ)))}.Finite ∧
      ∀ g ∈ core B δ (spacing K 4) (ε*(Real.log Z/24)),
        ∀ x : Fin 20 → K, Translate actFour W H (Real.log Z/24) g x →
          ∀ i, ‖mixedEmbedding K (x i)‖ ≤ C * Z^((1+5*ε)/(24*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨a,ha,h⟩ := beta_four q
  obtain ⟨C,hC,hb⟩ := core_boxFour B δ W hw H hH
  refine ⟨C,hC,fun Z ε hZ he => ⟨?_,hb Z ε hZ he⟩⟩
  exact (finite_cleared a ha _ (mul_nonneg hC.le
    (Real.rpow_nonneg (zero_le_one.trans hZ) _))).subset fun x hx => ⟨h x hx.1,hx.2⟩

theorem supportFive (q : PfaffianWeilBeta.Class K)
    (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    {I : Type} [Fintype I] (δ : I → PfaffianWeilBeta.Arch K)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z ε : ℝ, 1 ≤ Z → 0 ≤ ε →
      {x : Fin 50 → K | integral (PfaffianWeilBeta.beta q • model x) ∧
        ∀ i, ‖mixedEmbedding K (x i)‖ ≤ C * Z^((1+5*ε)/(60*(Module.finrank ℚ K:ℝ)))}.Finite ∧
      ∀ g ∈ core B δ (spacing K 5) (ε*(Real.log Z/60)),
        ∀ x : Fin 50 → K, Translate actFive W H (Real.log Z/60) g x →
          ∀ i, ‖mixedEmbedding K (x i)‖ ≤ C * Z^((1+5*ε)/(60*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨a,ha,h⟩ := beta_five q
  obtain ⟨C,hC,hb⟩ := core_boxFive B δ W hw H hH
  refine ⟨C,hC,fun Z ε hZ he => ⟨?_,hb Z ε hZ he⟩⟩
  exact (finite_cleared a ha _ (mul_nonneg hC.le
    (Real.rpow_nonneg (zero_le_one.trans hZ) _))).subset fun x hx => ⟨h x hx.1,hx.2⟩

end SelmerRank.HigherSiegel
