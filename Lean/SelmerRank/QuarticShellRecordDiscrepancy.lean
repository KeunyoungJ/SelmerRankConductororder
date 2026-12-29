import SelmerRank.QuarticShellCylinderDiscrepancy
import SelmerRank.RecordModulusPrecision

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticRecordPlaces (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) :=
  S ∪ idealPrimeSupport I

def quarticRecordOrders (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ)
    (v : QuarticRecordPlaces S I) : ℕ := recordPrecisionOrder S I c v.val

/-- Keep the transformed local residues as actual indices. No bijection identifying
a twisted residue with an untwisted residue of the same cardinality is required. -/
abbrev QuarticRecordCylinders (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K) (c : ℕ) :=
  RecordSubset I × TwistedResidueTuple (QuarticRecordPlaces S I) (quarticRecordOrders S I c) 5

theorem quarticRecordCylinders_finite (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    (c : ℕ) : Finite (QuarticRecordCylinders S I c) := by
  let : Finite (RecordSubset I) := Finite.of_equiv _ (recordSubsetEquiv I).symm
  let _ := twistedResidueTuple_finite (QuarticRecordPlaces S I) (quarticRecordOrders S I c) 5
  unfold QuarticRecordCylinders
  infer_instance

theorem quarticRecordCylinders_card (S : Finset (FinitePrime K)) (I : NonzeroIntegralIdeal K)
    (c : ℕ) : Nat.card (QuarticRecordCylinders S I c) =
      Nat.card (RecordResidues I (fun _ => recordModulus S I c) 5) := by
  let T := QuarticRecordPlaces S I
  let n := quarticRecordOrders S I c
  let J := recordModulus S I c
  have hfin : ∀ v ∉ T, recordPrecisionOrder S I c v = 0 := by
    intro v hv
    exact ite_eq_right hv
  have hn : (J.val.absNorm:ℝ) = ∏ v : T, primeNorm v.val^(n v) := by
    change ((idealOfOrders (recordPrecisionOrder S I c)).absNorm:ℝ) = _
    rw [idealOfOrders_eq_prod _ T hfin]
    have he := Finset.prod_attach T (fun v => primeNorm v^(recordPrecisionOrder S I c v))
    refine Eq.trans ?_ he.symm
    simp [map_prod,map_pow,primeNorm]
  have ht : Nat.card (TwistedResidueTuple T n 5) = J.val.absNorm^5 := by
    apply Nat.cast_injective (R:=ℝ)
    rw [twistedResidueTuple_card_real,Nat.cast_pow,hn,←Finset.prod_pow]
    simp_rw [pow_mul]
  change Nat.card (RecordSubset I × TwistedResidueTuple T n 5) =
    Nat.card (Σ _ : RecordSubset I, Fin 5 → (𝓞 K ⧸ J.val))
  rw [Nat.card_congr (Equiv.sigmaEquivProd _ _),Nat.card_prod,Nat.card_prod,ht,
    Nat.card_fun,show Nat.card (Fin 5) = 5 by simp,←Submodule.cardQuot_apply,←Ideal.absNorm_apply]

theorem quarticRecordCylinders_saving (S : Finset (FinitePrime K)) (c : ℕ) (δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z B : ℝ), 1 ≤ Z → 0 ≤ B →
      ∀ T : Finset (NonzeroIntegralIdeal K), (∀ I ∈ T, (I.val.absNorm:ℝ) ≤ Z^δ) →
      ∀ e : ∀ I, QuarticRecordCylinders S I c → ℝ,
      (∀ I ∈ T, ∀ z, |e I z| ≤ B*Z^(5/6-quarticLatticeSaving K)) →
      |∑ I ∈ T, ∑ᶠ z, e I z| ≤ C*B*Z^(5/6-quarticLatticeSaving K/2) := by
  obtain ⟨C,hc,h⟩ := recordLatticeError_saving (K:=K) 5 (2*c) (recordModulusConstant S c)
    (5/6) (quarticLatticeSaving K) δ hd quarticLatticeSaving_pos hsmall
  refine ⟨C,hc,?_⟩
  intro Z B hZ hB T hT e he
  apply h Z B hZ hB (fun I _ => recordModulus S I c) (fun I _ => recordModulus_norm_le S I c)
    T hT (fun I => ∑ᶠ z, e I z)
  intro I hI
  let _ := quarticRecordCylinders_finite S I c
  let : Fintype (QuarticRecordCylinders S I c) := Fintype.ofFinite _
  rw [←quarticRecordCylinders_card,finsum_eq_sum_of_fintype]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun z _ => he I hI z)).trans_eq
    (by simp [Nat.card_eq_fintype_card,mul_assoc]))

theorem archSignStabilizer_inv_le_one (σ : ArchSectionLabels K) :
    |(archSignStabilizer σ : ℝ)⁻¹| ≤ 1 := by
  have h : 1 ≤ archSignStabilizer σ := by
    unfold archSignStabilizer
    exact Finset.one_le_prod (fun v _ => by split <;> decide)
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

variable {P D : Type}

def quarticWeightedCylinderError (Ω : (P × ArchPair K) × D → Prop) (a : IntegralContent K)
    (S : Finset (FinitePrime K)) (c : ℕ) (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c)
    (w : ℝ) (t : P) : ℝ :=
  ∑ σ : ArchSectionLabels K, ∑ b : ArchSectionLabels K,
    w * (archSignStabilizer σ : ℝ)⁻¹ *
      quarticCylinderDeviation q (QuarticRecordPlaces S I) (quarticRecordOrders S I c) z.2
        (quarticShellWindow Ω σ b a Z hZ g t)

variable [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {Ω : (P × ArchPair K) × D → Prop}

/-- The record and its transformed residue may choose their own slice parameter
and signed coefficient. Each sign and section is counted with its actual
reciprocal stabilizer. No solubility test is imposed on the finite residue. -/
theorem quarticWeightedCylinderError_saving (hBW : BarroeroWidmerProjectionInput)
    (hΩ : RealExpRegion _ Ω) (a : IntegralContent K) (B : ℝ)
    (S : Finset (FinitePrime K)) (c : ℕ) (δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (g : QuarticArchGroup K) (ρ : ℝ), 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      quarticArchGrowth g B Z ρ →
      ∀ T : Finset (NonzeroIntegralIdeal K), (∀ I ∈ T, (I.val.absNorm:ℝ) ≤ Z^δ) →
      ∀ (w : ∀ I, QuarticRecordCylinders S I c → ℝ) (t : ∀ I, QuarticRecordCylinders S I c → P),
      (∀ I ∈ T, ∀ z, |w I z| ≤ 1) →
      |∑ I ∈ T, ∑ᶠ z, quarticWeightedCylinderError Ω a S c q Z (zero_lt_one.trans_le hZ)
          g I z (w I z) (t I z)| ≤ C * Z^(5/6-quarticLatticeSaving K/2) := by
  obtain ⟨A,hA,ha⟩ := quarticShellWindow_discrepancy hBW hΩ a B
  obtain ⟨C,hC,hc⟩ := quarticRecordCylinders_saving S c δ hd hsmall
  let N : ℝ := Fintype.card (ArchSectionLabels K)
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨C*(N*N*A),by positivity,?_⟩
  intro q Z hZ g ρ hρ hsmall' hg T hT w t hw
  apply hc Z (N*N*A) hZ (by positivity) T hT
  intro I hI z
  let E := Z^(5/6-quarticLatticeSaving K)
  let f (σ b : ArchSectionLabels K) :=
    w I z * (archSignStabilizer σ : ℝ)⁻¹ *
      quarticCylinderDeviation q (QuarticRecordPlaces S I) (quarticRecordOrders S I c) z.2
        (quarticShellWindow Ω σ b a Z (zero_lt_one.trans_le hZ) g (t I z))
  have hh (σ b : ArchSectionLabels K) : |f σ b| ≤ A*E := by
    unfold f
    rw [abs_mul,abs_mul]
    have hl := mul_le_mul (hw I hI z) (archSignStabilizer_inv_le_one σ) (abs_nonneg _) zero_le_one
    exact (mul_le_of_le_one_left (abs_nonneg _) (hl.trans_eq (one_mul _))).trans
      (ha q σ b _ _ z.2 _ Z hZ g ρ hρ hsmall' hg)
  change |∑ σ, ∑ b, f σ b| ≤ N*N*A*E
  calc
    _ ≤ ∑ σ, ∑ b, |f σ b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : ArchSectionLabels K, ∑ _ : ArchSectionLabels K, A*E :=
      Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun b _ => hh σ b
    _ = _ := by simp [N,mul_assoc]

end SelmerRank.QuarticPoint
