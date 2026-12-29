import SelmerRank.RecordDifference

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Filter Set
open scoped Classical NumberField ENNReal BigOperators Topology

namespace SelmerRank.HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable (S : Finset (FinitePrime K))

def activePrimes (x : AdelicVectors K (n+1)) : Finset (FinitePrime K) :=
  if h : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite then h.toFinset \ S else ∅

def selectedOrder (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) (v : FinitePrime K) : ℕ :=
  if v ∈ S ∪ T then localNatOrder v (D.eval (x v)) else 0

theorem selectedOrder_cofinite (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) :
    ∀ᶠ v in cofinite, D.selectedOrder S x T v=0 := by
  have h : ∀ᶠ v in cofinite, v ∉ S ∪ T := eventually_cofinite.mpr (by convert (S ∪ T).finite_toSet using 1; ext v; simp only [mem_ofPred_eq,not_not,Finset.mem_coe])
  exact h.mono fun v hv => by simp [selectedOrder,hv]

def selectedIdeal (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) : NonzeroIntegralIdeal K :=
  ⟨idealOfOrders (D.selectedOrder S x T),idealOfOrders_nonzero _ (D.selectedOrder_cofinite S x T)⟩

theorem selectedMultiplicity (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) (v : FinitePrime K) :
    idealPrimeMultiplicity (D.selectedIdeal S x T) v=D.selectedOrder S x T v :=
  idealPrimeMultiplicity_ofOrders _ (D.selectedOrder_cofinite S x T) _

theorem activePrimes_mem (x : AdelicVectors K (n+1))
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite) (v : FinitePrime K) :
    v ∈ D.activePrimes S x ↔ x v ∈ D.deepRegion v 2 ∧ v ∉ S := by
  simp [activePrimes,hfin]

theorem selectedSupport_diff (x : AdelicVectors K (n+1))
    (hnz : ∀ v, D.eval (x v) ≠ 0)
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite)
    (T : Finset (FinitePrime K)) (hT : T ⊆ D.activePrimes S x) :
    idealPrimeSupport (D.selectedIdeal S x T) \ S=T := by
  ext v
  rw [Finset.mem_sdiff,mem_idealPrimeSupport,D.selectedMultiplicity]
  constructor
  · rintro ⟨hv,hs⟩
    by_contra hvt
    exact hv (by simp [selectedOrder,hs,hvt])
  · intro hv
    obtain ⟨hdeep,hs⟩ := (D.activePrimes_mem S x hfin v).mp (hT hv)
    have hj : 2 ≤ localNatOrder v (D.eval (x v)) :=
      ((localResidueIdeal_iff v 2 _).mp hdeep).resolve_left (hnz v)
    exact ⟨by simp [selectedOrder,hv]; omega,hs⟩

theorem selectedIdeal_event (x : AdelicVectors K (n+1))
    (hnz : ∀ v, D.eval (x v) ≠ 0)
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite)
    (T : Finset (FinitePrime K)) (hT : T ⊆ D.activePrimes S x) :
    x ∈ D.recordEvent S (D.selectedIdeal S x T) := by
  intro v hv
  have hpos := (mem_idealPrimeSupport _ v).mp (show v ∈ idealPrimeSupport (D.selectedIdeal S x T) from hv)
  rw [D.selectedMultiplicity] at hpos
  have hm : v ∈ S ∪ T := by
    by_contra h
    exact hpos (by simp [selectedOrder,h])
  have hj : v ∈ S ∨ 2 ≤ localNatOrder v (D.eval (x v)) := by
    rcases Finset.mem_union.mp hm with hs|ht
    · exact .inl hs
    · have he := (D.activePrimes_mem S x hfin v).mp (hT ht)
      exact .inr (((localResidueIdeal_iff v 2 _).mp he.1).resolve_left (hnz v))
  change x v ∈ D.recordRegion S v (idealPrimeMultiplicity (D.selectedIdeal S x T) v)
  rw [D.selectedMultiplicity,selectedOrder,ite_eq_left hm,recordRegion,ite_eq_left hj]
  exact (localResidueIdeal_iff v _ _).mpr (.inr le_rfl)

def truncatedWeight (Y : ℝ) (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) : ℝ :=
  ∑ T ∈ ((D.activePrimes S x).powerset).filter
    (fun T => ((D.selectedIdeal S x T).val.absNorm:ℝ)≤Y), recordDifference (f x) T

def weightError (Y : ℝ) (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal |f x (D.activePrimes S x)-D.truncatedWeight S Y f x|

theorem weightError_majorant (Y : ℝ)
    (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hf : ∀ x J, |f x J|≤1) (x : AdelicVectors K (n+1))
    (hnz : ∀ v, D.eval (x v) ≠ 0)
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite) :
    D.weightError S Y f x ≤ ∑' I, D.discarded S Y I x := by
  let A := D.activePrimes S x
  let B := A.powerset.filter (fun T => Y < ((D.selectedIdeal S x T).val.absNorm:ℝ))
  have hB : B ⊆ A.powerset := Finset.filter_subset _ _
  have hsum : f x A-D.truncatedWeight S Y f x= ∑ T ∈ B, recordDifference (f x) T := by
    rw [←recordDifference_exact A (f x),truncatedWeight]
    have he := Finset.sum_filter_add_sum_filter_not A.powerset
      (fun T => ((D.selectedIdeal S x T).val.absNorm:ℝ)≤Y) (recordDifference (f x))
    have he' : A.powerset.filter (fun T => ¬((D.selectedIdeal S x T).val.absNorm:ℝ)≤Y)=B := by
      ext T
      simp [B,not_le]
    rw [he'] at he
    linarith
  unfold weightError
  change ENNReal.ofReal |f x A-D.truncatedWeight S Y f x| ≤ _
  rw [hsum]
  apply (ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun T hT => recordDifference_abs _ T (fun J _=>hf x J)))).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
  have hi : Set.InjOn (D.selectedIdeal S x) (B:Set (Finset (FinitePrime K))) := by
    intro T hT U hU he
    have ht := Finset.mem_powerset.mp (hB hT)
    have hu := Finset.mem_powerset.mp (hB hU)
    rw [←D.selectedSupport_diff S x hnz hfin T ht,←D.selectedSupport_diff S x hnz hfin U hu,he]
  apply le_trans (b:=∑ T ∈ B,D.discarded S Y (D.selectedIdeal S x T) x)
  · apply Finset.sum_le_sum
    intro T hT
    have ht := Finset.mem_powerset.mp (hB hT)
    have hcut := (Finset.mem_filter.mp hT).2
    unfold discarded recordCost
    rw [ite_eq_left hcut,Set.indicator_of_mem (D.selectedIdeal_event S x hnz hfin T ht)]
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    have hc : T.card ≤ (idealPrimeSupport (D.selectedIdeal S x T)).card := by
      calc
        T.card = (idealPrimeSupport (D.selectedIdeal S x T) \ S).card := congrArg Finset.card (D.selectedSupport_diff S x hnz hfin T ht).symm
        _ ≤ _ := Finset.card_le_card Finset.sdiff_subset
    exact pow_le_pow_right₀ (by norm_num) hc
  · calc
      _ = ∑ I ∈ B.image (D.selectedIdeal S x),D.discarded S Y I x := (Finset.sum_image (f:=fun I => D.discarded S Y I x) hi).symm
      _ ≤ _ := ENNReal.sum_le_tsum _

theorem signedIntegral_tail (hn : 0 < n) (he : 0 < e) (Y : ℝ) (hY : 0 < Y)
    (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hf : ∀ x J, |f x J|≤1) :
    (∫⁻ x,D.weightError S Y f x ∂vectorLaw K (n+1)) ≤
      ENNReal.ofReal ((∑' I,D.weightedRecordMass S I)/Y^(1/(4*e):ℝ)) := by
  apply D.integral_tail S hn he Y hY
  filter_upwards [D.record_ae (K:=K) hn he] with x hx
  exact D.weightError_majorant S Y f hf x hx.1 hx.2

end SelmerRank.HomogeneousDiscriminant
