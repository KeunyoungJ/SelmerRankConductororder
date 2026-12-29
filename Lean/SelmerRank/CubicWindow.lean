import SelmerRank.CubicArchAction

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {K : Type} [Field K] [NumberField K]

/-- The coordinates after a full archimedean window have the ten actual
split weights, uniformly over the compact parabolic and compact factors. -/
theorem archBand_bound (Ω W : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧ ∀ i j, ∀ g ∈ siegelBand Ω (torus i j) C, ∀ w ∈ W,
      ∀ (f : ArchSpace K) (D : ℝ), (∀ v l, ‖(f v).coordinates l‖ ≤ D) →
      ∀ v l, ‖((archAct g (archAct w f)) v).coordinates l‖ ≤
        B*D*cubicSplitWeight (4^i) (4^j) l := by
  let L := Icc (0:ℝ) 1
  let V := contract '' (Ω ×ˢ L ×ˢ L)
  have hL : IsCompact L := isCompact_Icc
  have hV : IsCompact V := (hc.prod (hL.prod hL)).image_of_continuousOn
    (contract_continuousOn.mono (Set.prod_mono hΩ (Set.Subset.refl _)))
  obtain ⟨B,hB,h⟩ := archCompact_bound _ ((hV.mul hk).mul hW)
  refine ⟨B,hB,?_⟩
  intro i j g hg w hw f D hD v l
  obtain ⟨u,hu,k,hk,rfl⟩ := mem_siegelBand.mp hg
  let A := torus (K:=K) i j
  have hx (m : ℕ) : (4:ℝ)⁻¹^m ∈ L :=
    ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hA : A⁻¹ * u * A ∈ V := ⟨_,⟨hu,hx i,hx j⟩,contract_torus u (hΩ hu) i j⟩
  have hprod : A⁻¹ * u * A * k * w ∈ V * (C : Set (CubicArchGroup K)) * W :=
    ⟨_,⟨_,hA,k,hk,rfl⟩,w,hw,rfl⟩
  have he : archAct (u*A*k) (archAct w f) = archAct A (archAct (A⁻¹*u*A*k*w) f) := by
    rw [←archAct_mul,←archAct_mul,show A*(A⁻¹*u*A*k*w)=u*A*k*w by group]
  rw [he,torus_coordinates]
  exact mul_le_mul_of_nonneg_right (h _ hprod f D hD v l)
    (cubicSplitWeight_nonneg (by positivity) (by positivity) _)

theorem archEmbed_mixed_bound (f : TernaryCubic K) (l : Fin 10) (R : ℝ)
    (h : ∀ v, ‖(archEmbed f v).coordinates l‖ ≤ R) :
    ‖mixedEmbedding K (f.coordinates l)‖ ≤ R := by
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [←QuarticPoint.archCompletionOfMixed_norm,QuarticPoint.archCompletionOfMixed_rational]
  simpa only [archEmbed,TernaryCubic.coordinates_ofCoordinates] using h v

/-- The untransformed representatives have a common isotropic height bound. -/
def WindowSupport (W : Set (CubicArchGroup K)) (H Z : ℝ) (g : CubicArchGroup K)
    (f : TernaryCubic K) : Prop :=
  ∃ w ∈ W, ∃ r : ArchSpace K,
    (∀ v l, ‖(r v).coordinates l‖ ≤ H*Z^(1/(12*(Module.finrank ℚ K:ℝ)))) ∧
      archEmbed f = archAct g (archAct w r)

theorem windowSupport_box (Ω W : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hW : IsCompact W)
    (a : Fin 10 → Kˣ) (H : ℝ) (hH : 0 < H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ γ : GL (Fin 3) K, ∀ Z : ℝ, 0 < Z → ∀ i j,
      ∀ g ∈ translatedBand (rationalElement γ)⁻¹ Ω C i j, ∀ f, WindowSupport W H Z g f →
      ∀ l, ‖mixedEmbedding K ((a l:K)*(f.transform γ.val).coordinates l)‖ ≤
        B * Z^(1/(12*(Module.finrank ℚ K:ℝ))) * cubicSplitWeight (4^i) (4^j) l := by
  obtain ⟨M,hM,h⟩ := archBand_bound Ω W C hc hΩ hk hW
  let B := max 1 ((∑ l, ‖mixedEmbedding K (a l:K)‖) * (M*H))
  refine ⟨B,le_max_left _ _,?_⟩
  intro γ Z hZ i j g hg f hf l
  obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hg
  obtain ⟨w,hw,r,hr,he⟩ := hf
  have hact : archEmbed (f.transform γ.val) = archAct u (archAct w r) := by
    rw [archEmbed_transform,he,←archAct_mul]
    change archAct (rationalElement γ * ((rationalElement γ)⁻¹ * u)) _ = _
    rw [mul_inv_cancel_left]
  have ht := archEmbed_mixed_bound (f.transform γ.val) l _
    (fun v => by rw [hact]; exact h i j u hu w hw r _ hr v l)
  have hB : ‖mixedEmbedding K (a l:K)‖ * (M*H) ≤ B :=
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f:=fun k => ‖mixedEmbedding K (a k:K)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ l)) (by positivity)).trans (le_max_right _ _)
  rw [map_mul]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_)
  calc
    _ = ‖mixedEmbedding K (a l:K)‖ * (M*H) * Z^(1/(12*(Module.finrank ℚ K:ℝ))) *
      cubicSplitWeight (4^i) (4^j) l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity))
      (cubicSplitWeight_nonneg (by positivity) (by positivity) _)


/-- Uniform weighted bound outside one square of two simple-root indices.
No regularity of the varying weight function is needed for this upper bound. -/
theorem windowSupport_tail (Ω W : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hC : CompactRows C) (hW : IsCompact W)
    (a : Fin 10 → Kˣ) (H : ℝ) (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (γ : GL (Fin 3) K) (I : Fin 10 → IntegralContent K)
      (Z : ℝ), 0 < Z → ∀ w : CubicArchGroup K → TernaryCubic K → ℝ≥0∞,
      (∀ g f, w g f ≠ 0 →
        w g f ≤ 1 ∧ (f.transform γ.val).CuspGood ∧
        (∀ l, (a l:K)*(f.transform γ.val).coordinates l ∈ ((I l).val:NFFractionalIdeal K)) ∧
        WindowSupport W H Z g f) →
      ∀ J : ℕ, (∫⁻ g in rankTwoBandTail (translatedBand (rationalElement γ)⁻¹ Ω C) J,
        ∑' f, w g f ∂cubicArchHaarMeasure K) ≤
        ENNReal.ofReal (M * Z^(5/6:ℝ) * (2:ℝ)⁻¹^J) := by
  obtain ⟨B,hB,hbox⟩ := windowSupport_box Ω W C hc hΩ hk hW a H hH
  obtain ⟨V,hV,hvol⟩ := cubicArchBand_tail Ω C hc hΩ hk hC
  have hn := cubicCuspConstant_nonneg (K:=K) B
  refine ⟨cubicCuspConstant K B * V.toReal * 8,by positivity,?_⟩
  intro γ I Z hZ w hw J
  refine (hvol (rationalElement γ)⁻¹ w γ I a Z B hZ hB ?_ J).trans_eq ?_
  · intro i j g hg f hf
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hw g f hf
    exact ⟨h₁,h₂,fun l => ⟨h₃ l,hbox γ Z hZ i j g hg f h₄ l⟩⟩
  · rw [ENNReal.ofReal_mul hn,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hn,ENNReal.ofReal_toReal hV,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    ring

end SelmerRank.CubicSiegel
