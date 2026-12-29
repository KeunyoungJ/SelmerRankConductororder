import SelmerRank.HigherWeilArea
import SelmerRank.HigherWeilOrbitVolume

/-! Reciprocal local weight on an orbit family. The measured set
consists of the arrivals in a test region. The size of the stabilizer
may vary with the parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilWeight
open HigherWeilPatchVolume HigherWeilFiberVolume HigherWeilOrbitVolume

variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K} {n : ℕ}
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {μ : Measure G} [SFinite μ]
    {f : G × (Fin 2 → LocalField v) → Fin n → LocalField v} {c : LocalField v}
    {T : Set (Fin 2 → LocalField v)} {P : Set (Fin n → LocalField v)}

local notation "X" => Fin n → LocalField v
local notation "Z" => Fin 2 → LocalField v

theorem reciprocal [One G] (hT : MeasurableSet T) (hP : MeasurableSet P)
    (h : ∀ p ∈ univ ×ˢ T, Around v μ f c p.1 p.2)
    (M : (X) → ℝ≥0∞) (hM : Measurable M) (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hmass : ∀ z ∈ T, μ {g | f (g,z) ∈ P} = M (f (1,z)) * b)
    (hinv : ∀ z ∈ T, ∀ g, M (f (g,z)) = M (f (1,z)))
    (hactive : ∀ z ∈ T, M (f (1,z)) ≠ 0 ∧ M (f (1,z)) ≠ ⊤)
    (d : (Z) → ℝ≥0∞)
    (hd : ∀ z ∈ T, ∀ g, count f (univ ×ˢ T) (f (g,z)) = d z)
    (hfinite : ∀ z ∈ T, d z ≠ 0 ∧ d z ≠ ⊤) :
    (∫⁻ y in f '' (univ ×ˢ T) ∩ P, (M y)⁻¹ ∂localFieldVectorHaar v n) =
      ENNReal.ofReal ‖c‖ * (b * ∫⁻ z in T, (d z)⁻¹ ∂localFieldVectorHaar v 2) := by
  let S : Set (G × (Z)) := univ ×ˢ T
  let q := count f S
  let φ := P.indicator (fun y => (q y)⁻¹ * (M y)⁻¹)
  have hS : MeasurableSet S := MeasurableSet.univ.prod hT
  have hq : Measurable q := (HigherWeilFiberVolume.area hS h).1
  have hφ : Measurable φ := (hq.inv.mul hM.inv).indicator hP
  have he := HigherWeilArea.rectangle MeasurableSet.univ hT h hφ
  have hl : (∫⁻ y in f '' S, q y * φ y ∂localFieldVectorHaar v n) =
      ∫⁻ y in f '' S ∩ P, (M y)⁻¹ ∂localFieldVectorHaar v n := by
    have hm := (HigherWeilFiberVolume.area hS h).2.1
    rw [Set.inter_comm _ P,←Measure.restrict_restrict hP,←lintegral_indicator hP]
    apply setLIntegral_congr_fun hm
    rintro _ ⟨⟨g,z⟩,hx,rfl⟩
    by_cases hy : f (g,z) ∈ P
    · change q (f (g,z)) * φ (f (g,z)) = _
      unfold φ
      rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,←mul_assoc,show q (f (g,z)) = d z from hd z hx.2 g,
        ENNReal.mul_inv_cancel (hfinite z hx.2).1 (hfinite z hx.2).2,one_mul]
    · simp [φ,hy]
  have hr (z : Z) (hz : z ∈ T) :
      (∫⁻ g in univ, φ (f (g,z)) ∂μ) = b * (d z)⁻¹ := by
    have hc : Continuous (fun g => f (g,z)) := by
      apply continuous_iff_continuousAt.mpr
      intro g
      obtain ⟨B,C,hB,_,hx,hC,_,hy,H⟩ := h (g,z) ⟨trivial,hz⟩
      exact (H.cont.continuousAt ((hB.prod hC).mem_nhds
        (show (g,z) ∈ B ×ˢ C from ⟨hx,hy⟩))).comp
        (f:=fun g => (g,z)) (continuous_id.prodMk continuous_const).continuousAt
    have hi : MeasurableSet {g | f (g,z) ∈ P} := hP.preimage hc.measurable
    have hf : (fun g => φ (f (g,z))) =
        {g | f (g,z) ∈ P}.indicator (fun _ => (d z)⁻¹ * (M (f (1,z)))⁻¹) := by
      funext g
      by_cases hy : f (g,z) ∈ P
      · rw [Set.indicator_of_mem (show g ∈ {g | f (g,z) ∈ P} from hy)]
        unfold φ
        rw [Set.indicator_of_mem hy,show q (f (g,z)) = d z from hd z hz g,hinv z hz g]
      · simp [φ,hy]
    rw [Measure.restrict_univ,hf,lintegral_indicator hi,lintegral_const,
      Measure.restrict_apply_univ,hmass z hz]
    calc
      _ = b * (d z)⁻¹ * ((M (f (1,z)))⁻¹ * M (f (1,z))) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (hactive z hz).1 (hactive z hz).2,mul_one]
  rw [←hl,he,←lintegral_const_mul' b _ hb]
  exact congrArg (ENNReal.ofReal ‖c‖ * ·) (setLIntegral_congr_fun hT hr)

theorem stabilizer [Group G] [MulAction G (Fin n → LocalField v)]
    (σ : (Z) → (X)) (hf : ∀ p, f p = p.1⁻¹ • σ p.2) (hs : Separate f T)
    (hT : MeasurableSet T) (hP : MeasurableSet P)
    (h : ∀ p ∈ univ ×ˢ T, Around v μ f c p.1 p.2)
    (M : (X) → ℝ≥0∞) (hM : Measurable M) (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hmass : ∀ z ∈ T, μ {g | f (g,z) ∈ P} = M (σ z) * b)
    (hinv : ∀ z ∈ T, ∀ g, M (f (g,z)) = M (σ z))
    (hactive : ∀ z ∈ T, M (σ z) ≠ 0 ∧ M (σ z) ≠ ⊤)
    (hfinite : ∀ z ∈ T, Finite (MulAction.stabilizer G (σ z))) :
    (∫⁻ y in f '' (univ ×ˢ T) ∩ P, (M y)⁻¹ ∂localFieldVectorHaar v n) =
      ENNReal.ofReal ‖c‖ * (b * ∫⁻ z in T,
        (Nat.card (MulAction.stabilizer G (σ z)) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  refine reciprocal hT hP h M hM b hb ?_ ?_ ?_
    (fun z => (Nat.card (MulAction.stabilizer G (σ z)) : ℝ≥0∞)) ?_ ?_
  · intro z hz
    rw [hinv z hz,hmass z hz]
  · intro z hz g
    rw [hinv z hz,hinv z hz]
  · intro z hz
    rw [hinv z hz]
    exact hactive z hz
  · intro z hz g
    let := hfinite z hz
    have he : domain f T (fun _ => True) = univ ×ˢ T := by
      ext p
      simp [domain]
    have hp := count_stabilizer σ f hf T (fun _ => True) hs (g,z) ⟨hz,trivial⟩
    rw [he,ENat.card_eq_coe_natCard,ENat.toENNReal_coe] at hp
    exact hp
  · intro z hz
    let := hfinite z hz
    exact ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne',ENNReal.natCast_ne_top _⟩

end SelmerRank.HigherWeilWeight
