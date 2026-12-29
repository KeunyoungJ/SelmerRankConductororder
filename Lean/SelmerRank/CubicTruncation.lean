import SelmerRank.CubicWindow

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {K : Type} [Field K] [NumberField K]

def reducedBody (D : Finset (GL (Fin 3) K)) (Ω : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (T : ℝ) : Set (CubicArchGroup K) :=
  ⋃ γ : D, ⋃ i : {i : ℕ // (2:ℝ)^i ≤ T}, ⋃ j : {j : ℕ // (2:ℝ)^j ≤ T},
    translatedBand (rationalElement γ.val)⁻¹ Ω C i.val j.val

def covered (D : Finset (GL (Fin 3) K)) (Ω : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (F : Set (CubicArchGroup K)) : Prop :=
  F ⊆ ⋃ γ : D, ⋃ i, ⋃ j, translatedBand (rationalElement γ.val)⁻¹ Ω C i j

def tail (γ : GL (Fin 3) K) (Ω : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (J : ℕ) := rankTwoBandTail (translatedBand (rationalElement γ)⁻¹ Ω C) J

omit [NumberField K] in
theorem reducedBody_measurable (D : Finset (GL (Fin 3) K)) (Ω : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (hc : IsCompact Ω) (hk : IsCompact (C : Set (CubicArchGroup K)))
    (T : ℝ) : MeasurableSet (reducedBody D Ω C T) :=
  MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (IsCompact.smul (rationalElement γ.val)⁻¹ ((hc.mul isCompact_singleton).mul hk)).isClosed.measurableSet

omit [NumberField K] in
theorem reducedBody_complement {D : Finset (GL (Fin 3) K)} {Ω : Set (CubicArchGroup K)}
    {C : Subgroup (CubicArchGroup K)} {F : Set (CubicArchGroup K)}
    (hF : covered D Ω C F) (T : ℝ) :
    ∃ J : ℕ, T < 2^J ∧ F \ reducedBody D Ω C T ⊆ ⋃ γ : D, tail γ.val Ω C J := by
  have hex := pow_unbounded_of_one_lt T (by norm_num : (1:ℝ)<2)
  let J := Nat.find hex
  refine ⟨J,Nat.find_spec hex,?_⟩
  rintro g ⟨hg,hg'⟩
  obtain ⟨γ,hγ⟩ := mem_iUnion.mp (hF hg)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hγ
  obtain ⟨j,hj⟩ := mem_iUnion.mp hi
  apply mem_iUnion.mpr
  refine ⟨γ,?_⟩
  by_cases h : J ≤ i
  · exact Or.inl (mem_iUnion.mpr ⟨i-J,mem_iUnion.mpr ⟨j,by rwa [Nat.add_sub_of_le h]⟩⟩)
  by_cases k : J ≤ j
  · exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j-J,by rwa [Nat.add_sub_of_le k]⟩⟩)
  have hu (l : ℕ) (hl : ¬ J ≤ l) : (2:ℝ)^l ≤ T := le_of_not_gt (Nat.find_min hex (lt_of_not_ge hl))
  exact (hg' (mem_iUnion.mpr ⟨γ,mem_iUnion.mpr ⟨⟨i,hu i h⟩,mem_iUnion.mpr ⟨⟨j,hu j k⟩,hj⟩⟩⟩)).elim

theorem splitWeight_body (i j : ℕ) (T : ℝ) (hi : (2:ℝ)^i ≤ T) (hj : (2:ℝ)^j ≤ T)
    (l : Fin 10) : cubicSplitWeight (4^i) (4^j) l ≤ T^6 := by
  have h₁ : (4:ℝ)^i ≤ T^2 := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hi _
  have h₂ : (4:ℝ)^j ≤ T^2 := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hj _
  have hm : cubicCoefficientExponents l 1+cubicCoefficientExponents l 2 ≤ 3 ∧
      cubicCoefficientExponents l 2 ≤ 3 := by fin_cases l <;> decide
  calc
    _ ≤ (4:ℝ)^i*(4^j)^2 := by
      rw [cubicSplitWeight,div_le_iff₀ (by positivity)]
      refine (mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)) hm.1)
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)) hm.2) (by positivity)
        (by positivity)).trans_eq ?_
      ring
    _ ≤ T^2*(T^2)^2 := mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)
    _ = T^6 := by ring

theorem reducedBody_action (D : Finset (GL (Fin 3) K)) (Ω W : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, ∀ g ∈ reducedBody D Ω C T, ∀ w ∈ W,
      ∀ (f : ArchSpace K) (R : ℝ), 0 ≤ R → (∀ v l, ‖(f v).coordinates l‖ ≤ R) →
        ∀ v l, ‖((archAct g (archAct w f)) v).coordinates l‖ ≤ B*R*T^6 := by
  obtain ⟨M,hM,hm⟩ := archBand_bound Ω W C hc hΩ hk hW
  let d := fun γ : D => (rationalElement γ.val)⁻¹
  obtain ⟨N,hN,hn⟩ := archCompact_bound (range d) (finite_range d).isCompact
  refine ⟨N*M,mul_pos hN hM,?_⟩
  intro T g hg w hw f R hR hf v l
  obtain ⟨γ,hγ⟩ := mem_iUnion.mp hg
  obtain ⟨i,hi⟩ := mem_iUnion.mp hγ
  obtain ⟨j,hj⟩ := mem_iUnion.mp hi
  obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hj
  have h₀ (v : InfinitePlace K) (l : Fin 10) :
      ‖((archAct u (archAct w f)) v).coordinates l‖ ≤ M*R*T^6 :=
    (hm _ _ _ hu w hw f R hf v l).trans (mul_le_mul_of_nonneg_left
      (splitWeight_body _ _ T i.property j.property l) (by positivity))
  change ‖((archAct (d γ * u) (archAct w f)) v).coordinates l‖ ≤ _
  rw [archAct_mul]
  exact (hn (d γ) (mem_range_self γ) _ _ h₀ v l).trans_eq (by ring)


theorem tail_volume (Ω : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hC : CompactRows C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (γ : GL (Fin 3) K) (J : ℕ),
      cubicArchHaarMeasure K (tail γ Ω C J) ≤ ENNReal.ofReal (M * (2:ℝ)⁻¹^J) := by
  obtain ⟨V,hV,h⟩ := cubicArchBand_volume Ω C hc hΩ hk hC
  refine ⟨V.toReal*8,by positivity,?_⟩
  intro γ J
  have hb (i j : ℕ) :
      (∫⁻ _ in translatedBand (rationalElement γ)⁻¹ Ω C i j, (1:ℝ≥0∞) ∂cubicArchHaarMeasure K) ≤
        V * (2:ℝ≥0∞)⁻¹^(i+j) := by
    rw [setLIntegral_const,one_mul,translatedBand,measure_smul]
    refine (h i j).trans (mul_le_mul_right ?_ V)
    rw [←ENNReal.inv_pow,←ENNReal.inv_pow,ENNReal.inv_le_inv]
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) Module.finrank_pos)
  have ht := rankTwoBandTail_bound (cubicArchHaarMeasure K) _ _ V hb J
  rw [setLIntegral_const,one_mul] at ht
  refine ht.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hV,
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  ring

theorem reducedBody_tail_integral {D : Finset (GL (Fin 3) K)} {Ω : Set (CubicArchGroup K)}
    {C : Subgroup (CubicArchGroup K)} {F : Set (CubicArchGroup K)} (hF : covered D Ω C F)
    (T : ℝ) (hT : 0 < T) (f : CubicArchGroup K → ℝ≥0∞)
    (M : D → ℝ) (hM : ∀ γ, 0 ≤ M γ)
    (h : ∀ (γ : D) (J : ℕ), (∫⁻ g in tail γ.val Ω C J, f g ∂cubicArchHaarMeasure K) ≤
      ENNReal.ofReal (M γ * (2:ℝ)⁻¹^J)) :
    (∫⁻ g in F \ reducedBody D Ω C T, f g ∂cubicArchHaarMeasure K) ≤
      ENNReal.ofReal ((∑ γ : D, M γ) * T⁻¹) := by
  obtain ⟨J,hJ,hsub⟩ := reducedBody_complement hF T
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
    (fun γ _ => mul_nonneg (hM γ) (by positivity))]
  apply Finset.sum_le_sum
  intro γ _
  refine (h γ J).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hM γ)))
  rw [inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le hT hJ.le

theorem reducedBody_volume (D : Finset (GL (Fin 3) K)) (Ω : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hC : CompactRows C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F, covered D Ω C F → ∀ T, 0 < T →
      cubicArchHaarMeasure K (F \ reducedBody D Ω C T) ≤ ENNReal.ofReal (M*T⁻¹) := by
  obtain ⟨V,hV,h⟩ := tail_volume Ω C hc hΩ hk hC
  refine ⟨∑ _ : D, V,Finset.sum_nonneg (fun _ _ => hV),?_⟩
  intro F hF T hT
  simpa only [setLIntegral_const,one_mul] using
    reducedBody_tail_integral hF T hT (fun _ => 1) (fun _ => V) (fun _ => hV)
      (fun γ J => by rw [setLIntegral_const,one_mul]; exact h γ.val J)


theorem reducedBody_weighted (D : Finset (GL (Fin 3) K)) (Ω W : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hC : CompactRows C) (hW : IsCompact W)
    (a : D → Fin 10 → Kˣ) (H : ℝ) (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : Set (CubicArchGroup K)), MeasurableSet F → covered D Ω C F →
      ∀ (I : D → Fin 10 → IntegralContent K) (Z T : ℝ), 0 < Z → 0 < T →
      ∀ w : CubicArchGroup K → TernaryCubic K → ℝ≥0∞,
      (∀ g ∈ F \ reducedBody D Ω C T, ∀ f, w g f ≠ 0 →
        w g f ≤ 1 ∧ WindowSupport W H Z g f ∧ ∀ γ : D,
          (f.transform γ.val.val).CuspGood ∧
          ∀ l, (a γ l:K)*(f.transform γ.val.val).coordinates l ∈ ((I γ l).val:NFFractionalIdeal K)) →
      (∫⁻ g in F \ reducedBody D Ω C T, ∑' f, w g f ∂cubicArchHaarMeasure K) ≤
        ENNReal.ofReal (M * Z^(5/6:ℝ) * T⁻¹) := by
  choose M hM h using fun γ : D => windowSupport_tail Ω W C hc hΩ hk hC hW (a γ) H hH
  refine ⟨∑ γ, M γ,Finset.sum_nonneg (fun γ _ => hM γ),?_⟩
  intro F hm hF I Z T hZ hT w hw
  let E := F \ reducedBody D Ω C T
  have hE : MeasurableSet E := hm.diff (reducedBody_measurable D Ω C hc hk T)
  let w' := fun g f => if g ∈ E then w g f else 0
  have hs (γ : D) (g : CubicArchGroup K) (f : TernaryCubic K) (hf : w' g f ≠ 0) :
      w' g f ≤ 1 ∧ (f.transform γ.val.val).CuspGood ∧
      (∀ l, (a γ l:K)*(f.transform γ.val.val).coordinates l ∈ ((I γ l).val:NFFractionalIdeal K)) ∧
      WindowSupport W H Z g f := by
    by_cases hg : g ∈ E
    · simp only [w',ite_eq_left hg] at hf ⊢
      obtain ⟨h₁,h₂,h₃⟩ := hw g hg f hf
      exact ⟨h₁,(h₃ γ).1,(h₃ γ).2,h₂⟩
    · exact (hf (ite_eq_right hg)).elim
  have hb := reducedBody_tail_integral hF T hT (fun g => ∑' f, w' g f)
    (fun γ => M γ * Z^(5/6:ℝ)) (fun γ => mul_nonneg (hM γ) (by positivity))
    (fun γ J => h γ γ.val (I γ) Z hZ w' (hs γ) J)
  rw [← Finset.sum_mul] at hb
  refine le_trans (setLIntegral_mono' hE ?_) hb
  intro g hg
  change g ∈ E at hg
  simp only [w',ite_eq_left hg,le_refl]

end SelmerRank.CubicSiegel


