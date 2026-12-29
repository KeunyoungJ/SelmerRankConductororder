import SelmerRank.CubicPacking
import SelmerRank.RankOneSiegelDomain

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicBandExponent (n i j : ℕ) : ℕ := 4*n*(i+j)

theorem cubicDyadicPacking (S : Finset (TernaryCubic K)) (g : GL (Fin 3) K)
    (I : Fin 10 → IntegralContent K) (a : Fin 10 → Kˣ)
    (Z B : ℝ) (i j : ℕ) (hZ : 0 < Z) (hB : 1 ≤ B)
    (hgood : ∀ f ∈ S, (f.transform g.val).CuspGood)
    (hbox : ∀ f ∈ S, ∀ l : Fin 10, let y := (a l:K)*(f.transform g.val).coordinates l
      y ∈ ((I l).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K y‖ ≤ B*Z^(1/(12*(Module.finrank ℚ K:ℝ)))*
        cubicSplitWeight (4^i) (4^j) l) :
    (S.card:ℝ) ≤ cubicCuspConstant K B * Z^(5/6:ℝ) *
      2^cubicBandExponent (Module.finrank ℚ K) i j * (2:ℝ)⁻¹^(i+j) := by
  let n := Module.finrank ℚ K
  have hn : 1 ≤ n := Module.finrank_pos (R:=ℚ) (M:=K)
  have h := cubicCuspPacking S g I a Z (4^i) (4^j) B hZ
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hB hgood hbox
  have hh : (2:ℝ)^(i+j) ≤ max ((4^i)^n) ((4^j)^n) := by
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
    rcases le_total i j with h|h
    · exact le_max_of_le_right (pow_le_pow_right₀ (by norm_num)
        ((show i+j ≤ 2*j by omega).trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hn))))
    · exact le_max_of_le_left (pow_le_pow_right₀ (by norm_num)
        ((show i+j ≤ 2*i by omega).trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hn))))
  have he : ((4:ℝ)^i*4^j)^(2*n)=2^cubicBandExponent n i j := by
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_add,←pow_mul,←pow_mul]
    congr 1
    unfold cubicBandExponent
    ring
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg S.card)).trans
    (h.trans_eq (congrArg (fun x=>cubicCuspConstant K B * Z^(5/6:ℝ) * x) he))

section Measure
variable {G : Type*} [MeasurableSpace G] (μ : Measure G)

def rankTwoBandTail (A : ℕ → ℕ → Set G) (J : ℕ) : Set G :=
  (⋃ i, ⋃ j, A (J+i) j) ∪ (⋃ i, ⋃ j, A i (J+j))

theorem rankTwoBandTail_bound (A : ℕ → ℕ → Set G) (f : G → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ i j, (∫⁻ g in A i j, f g ∂μ) ≤ C * (2:ℝ≥0∞)⁻¹^(i+j))
    (J : ℕ) :
    (∫⁻ g in rankTwoBandTail A J, f g ∂μ) ≤ C * (2:ℝ≥0∞)⁻¹^J * 8 := by
  have ht (U : ℕ → ℕ → Set G)
      (hu : ∀ i j, (∫⁻ g in U i j, f g ∂μ) ≤ C * (2:ℝ≥0∞)⁻¹^(J+i+j)) :
      (∫⁻ g in ⋃ i, ⋃ j, U i j, f g ∂μ) ≤ C * (2:ℝ≥0∞)⁻¹^J * 4 := by
    refine (lintegral_iUnion_le _ _).trans ?_
    calc
      _ ≤ ∑' i : ℕ, ∑' j : ℕ, C * (2:ℝ≥0∞)⁻¹^(J+i+j) :=
        ENNReal.tsum_le_tsum fun i => (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum (hu i))
      _ = _ := by
        simp_rw [pow_add,←mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,
          ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
        ring
  refine (lintegral_union_le _ _ _).trans ?_
  have h₁ := ht (fun i j => A (J+i) j) (fun i j => h _ _)
  have h₂ := ht (fun i j => A i (J+j)) (fun i j => by
    rw [show J+i+j=i+(J+j) by omega]; exact h _ _)
  exact (add_le_add h₁ h₂).trans_eq (by ring)


theorem rankTwoBandTail_bound_of_pointwise (A : ℕ → ℕ → Set G)
    (f : G → ℝ≥0∞) (n : ℕ) (C V : ℝ≥0∞)
    (hvol : ∀ i j, μ (A i j) ≤ V * (2:ℝ≥0∞)⁻¹^cubicBandExponent n i j)
    (hcnt : ∀ i j, ∀ g ∈ A i j, f g ≤ C * 2^cubicBandExponent n i j * (2:ℝ≥0∞)⁻¹^(i+j))
    (J : ℕ) :
    (∫⁻ g in rankTwoBandTail A J, f g ∂μ) ≤ C * V * (2:ℝ≥0∞)⁻¹^J * 8 := by
  apply rankTwoBandTail_bound
  intro i j
  refine (setLIntegral_mono measurable_const (hcnt i j)).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right (hvol i j) _).trans_eq ?_
  rw [←ENNReal.inv_pow (n:=cubicBandExponent n i j)]
  calc
    _ = C * V * (2:ℝ≥0∞)⁻¹^(i+j) * (2^cubicBandExponent n i j * (2^cubicBandExponent n i j)⁻¹) := by
      ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness),mul_one]

theorem cubicDyadicTail_bound (A : ℕ → ℕ → Set G)
    (S : G → Finset (TernaryCubic K)) (w : G → TernaryCubic K → ℝ)
    (δ : GL (Fin 3) K) (I : Fin 10 → IntegralContent K) (a : Fin 10 → Kˣ)
    (Z B : ℝ) (hZ : 0 < Z) (hB : 1 ≤ B) (V : ℝ≥0∞)
    (hvol : ∀ i j, μ (A i j) ≤ V * (2:ℝ≥0∞)⁻¹^cubicBandExponent (Module.finrank ℚ K) i j)
    (hS : ∀ i j, ∀ g ∈ A i j, ∀ f ∈ S g, |w g f| ≤ 1 ∧ (f.transform δ.val).CuspGood ∧
      ∀ l : Fin 10, let y := (a l:K)*(f.transform δ.val).coordinates l
      y ∈ ((I l).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K y‖ ≤ B*Z^(1/(12*(Module.finrank ℚ K:ℝ)))*
        cubicSplitWeight (4^i) (4^j) l)
    (J : ℕ) :
    (∫⁻ g in rankTwoBandTail A J, ENNReal.ofReal |∑ f ∈ S g, w g f| ∂μ) ≤
      ENNReal.ofReal (cubicCuspConstant K B * Z^(5/6:ℝ)) * V * (2:ℝ≥0∞)⁻¹^J * 8 := by
  apply rankTwoBandTail_bound_of_pointwise μ A _ _ _ V hvol
  intro i j g hg
  have hcnt := cubicDyadicPacking (S g) δ I a Z B i j hZ hB
    (fun f hf => (hS i j g hg f hf).2.1) (fun f hf => (hS i j g hg f hf).2.2)
  have hw : |∑ f ∈ S g, w g f| ≤ ((S g).card:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun f hf => (hS i j g hg f hf).1).trans_eq ?_
    simp
  refine (ENNReal.ofReal_le_ofReal (hw.trans hcnt)).trans_eq ?_
  have hn := cubicCuspConstant_nonneg (K:=K) B
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]

theorem cubicDyadicTSumTail_bound (A : ℕ → ℕ → Set G)
    (w : G → TernaryCubic K → ℝ≥0∞)
    (δ : GL (Fin 3) K) (I : Fin 10 → IntegralContent K) (a : Fin 10 → Kˣ)
    (Z B : ℝ) (hZ : 0 < Z) (hB : 1 ≤ B) (V : ℝ≥0∞)
    (hvol : ∀ i j, μ (A i j) ≤ V * (2:ℝ≥0∞)⁻¹^cubicBandExponent (Module.finrank ℚ K) i j)
    (hS : ∀ i j, ∀ g ∈ A i j, ∀ f, w g f ≠ 0 → w g f ≤ 1 ∧ (f.transform δ.val).CuspGood ∧
      ∀ l : Fin 10, let y := (a l:K)*(f.transform δ.val).coordinates l
      y ∈ ((I l).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K y‖ ≤ B*Z^(1/(12*(Module.finrank ℚ K:ℝ)))*
        cubicSplitWeight (4^i) (4^j) l)
    (J : ℕ) :
    (∫⁻ g in rankTwoBandTail A J, ∑' f, w g f ∂μ) ≤
      ENNReal.ofReal (cubicCuspConstant K B * Z^(5/6:ℝ)) * V * (2:ℝ≥0∞)⁻¹^J * 8 := by
  apply rankTwoBandTail_bound_of_pointwise μ A _ _ _ V hvol
  intro i j g hg
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  let S := T.filter fun f => w g f ≠ 0
  have hs f (hf : f ∈ S) := hS i j g hg f (Finset.mem_filter.mp hf).2
  have he : ∑ f ∈ S, w g f = ∑ f ∈ T, w g f :=
    Finset.sum_filter_of_ne (fun _ _ hn => hn)
  rw [←he]
  have hcnt := cubicDyadicPacking S δ I a Z B i j hZ hB
    (fun f hf => (hs f hf).2.1) (fun f hf => (hs f hf).2.2)
  have hn := cubicCuspConstant_nonneg (K:=K) B
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal hcnt).trans_eq ?_)
  · rw [ENNReal.ofReal_natCast]
    exact (Finset.sum_le_sum (fun f hf => (hs f hf).1)).trans_eq (by simp)
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]

end Measure

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Finite families of separated unipotent translates suffice for Haar
decay in rank two. Their cardinality matches the product of the three
positive-root norms. -/
theorem cubicSiegelBand_volume (P C : Subgroup G) (Ω B D : Set G)
    (hΩ : Ω ⊆ (P : Set G)) (hc : IsCompact Ω) (hC : IsCompact (C : Set G))
    (a : G) (ha : a ∈ P) (hcomm : ∀ k ∈ P, k ∈ C → Commute a k)
    (hd : ∀ g ∈ Ω, a⁻¹ * g * a ∈ D) (n i j : ℕ)
    (u : Fin (2^cubicBandExponent n i j) → G) (hu : ∀ k, u k ∈ P)
    (hsep : ∀ k l, k ≠ l → (u k)⁻¹ * u l ∉ Ω * (C : Set G) * Ω⁻¹)
    (hb : ∀ k, a⁻¹ * u k * a ∈ B) :
    μ (siegelBand Ω a C) ≤ μ (B * D * (C : Set G)) * (2:ℝ≥0∞)⁻¹^cubicBandExponent n i j := by
  let S := siegelBand Ω a C
  let F := fun k => (a⁻¹ * u k) • S
  have hpair : Pairwise (Function.onFun Disjoint F) := fun k l hkl =>
    siegelBand_disjoint P C Ω hΩ a ha hcomm (u k) (u l) (hu k) (hu l) (hsep _ _ hkl)
  have hcS : IsCompact S := (hc.mul isCompact_singleton).mul hC
  have hm (k) : MeasurableSet (F k) := (hcS.smul (a⁻¹ * u k)).isClosed.measurableSet
  have hsub : (⋃ k, F k) ⊆ B * D * (C : Set G) :=
    Set.iUnion_subset fun k => siegelBand_subset hd (hb k)
  have he (k) : μ (F k)=μ S := measure_smul μ _ S
  have hle : (2:ℝ≥0∞)^cubicBandExponent n i j * μ S ≤ μ (B * D * (C : Set G)) := by
    have hh := measure_mono (μ:=μ) hsub
    rw [measure_iUnion hpair hm,tsum_fintype] at hh
    simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat] using hh
  rw [←ENNReal.inv_pow,mul_comm _ ((_ ^ _ : ℝ≥0∞)⁻¹),←ENNReal.div_eq_inv_mul]
  exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).mpr
    (by rw [mul_comm]; exact hle)

end Group

end SelmerRank


