import SelmerRank.CubicSectionSaving
import SelmerRank.CubicNonsectionComparison
import SelmerRank.CubicVariance

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory SelmerRank.HomogeneousDiscriminant
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSectionSaving CubicSiegel QuarticPoint CubicArchVolume
variable {K : Type} [Field K] [NumberField K]

theorem cubicSectionPrime (p : ℕ) (hp : p.Prime) :
    ∃ v : FinitePrime K, (p:𝓞 K) ∈ v.asIdeal := by
  let I := Ideal.span ({(p:ℤ)} : Set ℤ)
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hi : I ≠ ⊥ := by simp [I,hp.ne_zero]
  let : I.IsMaximal := ((Ideal.span_singleton_prime hp'.ne_zero).mpr hp').isMaximal_of_ne_bot hi
  obtain ⟨J,hJ,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 K) I
  let : J.IsPrime := hJ.isPrime
  let : J.LiesOver I := hl
  refine ⟨⟨J,hJ.isPrime,Ideal.ne_bot_of_mem_primesOver hi ⟨hJ.isPrime,hl⟩⟩,?_⟩
  have he : (p:ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  rw [hl.over] at he
  simpa using he

theorem cubicSectionResidues (v : FinitePrime K) (p : ℕ) (hp : p.Prime) (hl : 768 ≤ p)
    (hv : (p:𝓞 K) ∈ v.asIdeal) :
    ∃ A : Set (Fin 10 → (𝓞 K ⧸ v.asIdeal)),
      64*A.ncard ≤ 63*(Nat.card (𝓞 K ⧸ v.asIdeal))^10 ∧
      ∀ x : Fin 10 → 𝓞 K, (fun i => residueMap v (x i)) ∈ residueCandidates (LocalResidue v) →
        (fun i => Ideal.Quotient.mk v.asIdeal (x i)) ∈ A := by
  have hc : residueCharacteristic v = p :=
    (hp.eq_one_or_self_of_dvd _ (ringChar.dvd ((residue_nat_eq_zero_iff v p).mpr hv))).resolve_left
      (residueCharacteristic_prime v).ne_one
  have hn (m : ℕ) (hm : 0 < m) (h : m < p) : (m:LocalResidue v) ≠ 0 := by
    intro he
    have hd : residueCharacteristic v ∣ m := ringChar.dvd he
    rw [hc] at hd
    exact h.not_ge (Nat.le_of_dvd hm hd)
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  have hq : 768 ≤ Nat.card (LocalResidue v) := by
    rw [Nat.card_eq_fintype_card]
    exact hl.trans (Nat.le_of_dvd Fintype.card_pos (by
      rw [←hc]
      exact ringChar.dvd (FiniteField.cast_card_eq_zero (LocalResidue v))))
  let e := Equiv.piCongrRight (fun _ : Fin 10 => (localResidueFieldEquiv v).toEquiv)
  refine ⟨e ⁻¹' residueCandidates (LocalResidue v),?_,fun x hx => hx⟩
  rw [Set.ncard_preimage_of_injective_subset_range e.injective (by rw [e.range_eq_univ]; exact Set.subset_univ _),
    Nat.card_congr (localResidueFieldEquiv v).toEquiv]
  exact residueCandidates_bound _ (by simpa using hn 2 (by decide) (by omega))
    (by simpa using hn 3 (by decide) (by omega)) hq

theorem cubicSectionCoord (K : Type) [Field K] [NumberField K] :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : 𝓞 K, ∀ j, |((RingOfIntegers.basis K).repr x j : ℝ)| ≤
      R * ‖mixedEmbedding K (x:K)‖ := by
  let b := latticeBasis K
  let f := fun j => (b.coord j).toContinuousLinearMap
  refine ⟨max 1 (∑ j, ‖f j‖),le_max_left _ _,?_⟩
  intro x j
  have he : (f j) (mixedEmbedding K (x:K)) = ((RingOfIntegers.basis K).repr x j : ℝ) := by
    change (latticeBasis K).repr _ j = _
    rw [latticeBasis_repr_apply,integralBasis_repr_apply]
    simp
  rw [←he,←Real.norm_eq_abs]
  exact (f j).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f:=fun i => ‖f i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (le_max_right _ _)) (norm_nonneg _))

theorem cubicSectionExponent (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hr : 10*ρ ≤ 1/(192*(Module.finrank ℚ K:ℝ))) :
    cubicBoxExponent K ρ * (10*(Module.finrank ℚ K:ℝ)-1/8) ≤
      5/6 - 1/(192*(Module.finrank ℚ K:ℝ)) := by
  let n := (Module.finrank ℚ K:ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  change (1/12+ρ)/n * (10*n-1/8) ≤ 5/6 - 1/(192*n)
  change 10*ρ ≤ 1/(192*n) at hr
  have h : 0 ≤ ρ / n := div_nonneg hρ hn.le
  rw [show (1/12+ρ)/n * (10*n-1/8) = 5/6 + 10*ρ - 2*(1/(192*n)) - ρ/n/8 by
    field_simp; ring]
  linarith

theorem cubicSectionBoxCount (q : CubicAdelicClass K)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : 10*ρ ≤ 1/(192*(Module.finrank ℚ K:ℝ))) (R : ℝ) :
    ∃ D Z₀ : ℝ, 0 ≤ D ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀, ∀ T : Finset (CubicBodyPoint q),
      (∀ x ∈ T, x.val.SectionEquivalent ∧
        ∀ i, ‖cubicMixedCoeffs x.val i‖ ≤ R * Z^(cubicBoxExponent K ρ)) →
      (T.card:ℝ) ≤ D * Z^(5/6 - 1/(192*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨c,_⟩ := cubicRecordClearing_exists q ∅ ∅
  obtain ⟨M,hM,hcoord⟩ := cubicSectionCoord K
  obtain ⟨C,hC,hcount⟩ := CubicVariance.integral_bound K 768
  let E := 10*(Module.finrank ℚ K:ℝ)-1/8
  let L := max 1 (M*‖mixedEmbedding K (c.d:K)‖*R)
  have hl : 1 ≤ L := le_max_left _ _
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hM' := zero_lt_one.trans_le hM
  have hL' := zero_lt_one.trans_le hl
  refine ⟨C*L^E,2,by positivity,le_rfl,?_⟩
  intro Z hZ T hT
  have hz : 1 ≤ Z := by linarith
  have hz' := zero_lt_one.trans_le hz
  let B := L * Z^(cubicBoxExponent K ρ)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hl
    (Real.one_le_rpow hz (by unfold cubicBoxExponent; positivity))
  have hc : ((T.image c.point).card:ℝ) ≤ C * B^E := by
    apply hcount B hB
    · rintro y hy ⟨i,j⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      refine (hcoord (c.point x i) j).trans ?_
      rw [c.coeff,map_mul]
      apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hM'.le).trans
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((hT x hx).2 i) (norm_nonneg _)) hM'.le).trans
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · intro p hp h₁ _
      obtain ⟨v,hv⟩ := cubicSectionPrime (K:=K) p hp
      obtain ⟨A,hA,ha⟩ := cubicSectionResidues v p hp h₁ hv
      refine ⟨v,hv,A,hA,?_⟩
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ha _ (cleared_reduction_mem v (hInv v) c x (hT x hx).1)
  rw [Finset.card_image_of_injective _ c.injective] at hc
  refine hc.trans ?_
  unfold B
  rw [Real.mul_rpow hL'.le (by positivity),←Real.rpow_mul hz'.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz
    (cubicSectionExponent ρ hρ hr)) (by positivity)

theorem cubicSectionBody_bound (a : IntegralContent K) (q : CubicAdelicClass K)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (β : BetaDomain (cubicAdelicNormalizedBeta q))
    {B d : ℝ} (hw : CubicArchVolume.GoodWindow K B d) (ha : ShellBound a B)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : 10*ρ ≤ 1/(192*(Module.finrank ℚ K:ℝ))) :
    ∃ D Z₀ : ℝ, 0 ≤ D ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀,
      let G := β.body (cubicBodyCutoff K Z ρ)
      let s := ∫⁻ g in G, cubicSectionMass a q d Z g ∂cubicArchHaarMeasure K
      s ≠ ⊤ ∧ s.toReal ≤ D * Z^(5/6 - 1/(192*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨H,hH,hbox⟩ := cubicShellSection_box a
  let W := cubicSmallWindow K d
  have hW := cubicSmallWindow_compact d hw.det
  obtain ⟨R,_,hb⟩ := cubicBetaBody_box q β W hW H hH
  obtain ⟨D,Z₀,hD,hZ₀,hcount⟩ := cubicSectionBoxCount q hInv ρ hρ hr R
  let μ := cubicArchHaarMeasure K
  refine ⟨D*μ.real β.F,Z₀,mul_nonneg hD measureReal_nonneg,hZ₀,?_⟩
  intro Z hZ G s
  have hz : 1 ≤ Z := by linarith
  have hz' := zero_lt_one.trans_le hz
  let e := 5/6 - 1/(192*(Module.finrank ℚ K:ℝ))
  have hpoint (g) (hg : g ∈ G) : cubicSectionMass a q d Z g ≤ ENNReal.ofReal (D*Z^e) := by
    let A := (cubicBetaBody_support_finite q β W hW H hH Z ρ hz g hg).toFinset
    let T := A.filter (fun x => x.val.SectionEquivalent)
    have ht (x) (hx : x ∈ T) := Finset.mem_filter.mp hx
    have hc := hcount Z hZ T (fun x hx => ⟨(ht x hx).2,
      hb Z ρ hz g hg x.val ((Set.Finite.mem_toFinset _).mp (ht x hx).1).1⟩)
    rw [cubicSectionMass,tsum_eq_sum (s:=T)]
    · refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ≥0∞)) ?_).trans ?_
      · intro x hx
        rw [ite_eq_left (ht x hx).2]
        have hf := ENNReal.ofReal_le_ofReal (cubicFullVectorWeight_mem a (cubicBodyVector q x)).2
        rw [ENNReal.ofReal_one] at hf
        by_cases he : cubicBodyArchWeight a Z d g x.val = 0
        · rw [he,mul_zero]; exact zero_le
        obtain ⟨hd,hp,hh⟩ := cubicBodyArchWeight_support a Z d g x.val he
        rw [cubicBodyArchWeight_eq a Z d hz' g (shellSection_injective hw a ha Z hz') _ hd hp,
          ite_eq_left hh]
        exact (mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))).trans hf
      · rw [Finset.sum_const,nsmul_eq_mul,mul_one,←ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hc
    · intro x hx
      split
      · rename_i ht'
        have he : cubicBodyArchWeight a Z d g x.val = 0 := by
          by_contra h
          obtain ⟨hd,hp,w,hw',he⟩ := cubicBodyArchWeight_support a Z d g x.val h
          exact hx (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            ⟨⟨w,hw',_,hbox Z hz' _ hp,he⟩,hd⟩,ht'⟩)
        rw [he,mul_zero]
      · rfl
  have hs : s ≤ ENNReal.ofReal (D*Z^e) * μ β.F := by
    refine (setLIntegral_mono' (β.body_measurable _) hpoint).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
  have htop : ENNReal.ofReal (D*Z^e) * μ β.F ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top β.finite
  refine ⟨(hs.trans_lt (lt_top_iff_ne_top.mpr htop)).ne,?_⟩
  refine (ENNReal.toReal_mono htop hs).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  change D*Z^e*μ.real β.F = D*μ.real β.F*Z^e
  ring

end SelmerRank.CubicPoint
