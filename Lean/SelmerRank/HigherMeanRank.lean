import SelmerRank.HigherSignedIncrement
import SelmerRank.ActualMordellWeilMultiplication
import Mathlib.FieldTheory.Finiteness

/-! The prime Selmer ranks derived from Selmer averages, and the rank
consequences that use neither the parity input nor Sha finiteness. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter
open scoped Classical NumberField Topology
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def primeSelmerDimension (p : ℕ) [Fact p.Prime] (E : IsoClass K) : ℕ :=
  let G := SelmerClasses (shortCurve E.out) p
  letI : Module (ZMod p) G := AddCommGroup.zmodModule (selmer_level_kills (W:=shortCurve E.out) (m:=p))
  Module.finrank (ZMod p) G

theorem prime_module_card {M : Type} [AddCommGroup M] [Finite M] (p : ℕ) [Fact p.Prime]
    (h : ∀ x : M, p • x = 0) :
    Nat.card M = p ^ (letI : Module (ZMod p) M := AddCommGroup.zmodModule h
      Module.finrank (ZMod p) M) := by
  let V : Module (ZMod p) M := AddCommGroup.zmodModule h
  have hf : Module.Finite (ZMod p) M := Module.Finite.of_finite
  have eq := @Module.natCard_eq_pow_finrank (ZMod p) M inferInstance inferInstance V hf
  rw [Nat.card_zmod] at eq
  exact eq

theorem prime_selmer_card (p : ℕ) [Fact p.Prime] (E : IsoClass K)
    [Finite (SelmerClasses (shortCurve E.out) p)] :
    Nat.card (SelmerClasses (shortCurve E.out) p) = p ^ primeSelmerDimension p E := by
  exact prime_module_card p (selmer_level_kills (W:=shortCurve E.out) (m:=p))

theorem prime_rank_line (p : ℝ) (hp : 2 ≤ p) (n : ℕ) :
    p + p * (p-1) * ((n:ℝ)-1) ≤ p^n := by
  cases n with
  | zero => norm_num; nlinarith
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      have h : p ≤ p^(n+1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
      rw [pow_succ]
      push_cast at ih ⊢
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ p-1 by linarith)]

variable (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
variable (h : FiniteCutoffs ((actualConductorData hC).family negative))

theorem prime_rank_limsup (p : ℕ) [Fact p.Prime]
    (hne : Populated F₀ h) (hfin : ∀ E, Finite ((F₀).selmer p E))
    (ht : Tendsto (selmerAverage F₀ h p) atTop (𝓝 ((p:ℝ)+1))) :
    IsBoundedUnder (· ≤ ·) atTop (avg F₀ h (fun E => (primeSelmerDimension p E : ℝ))) ∧
      limsup (avg F₀ h (fun E => (primeSelmerDimension p E : ℝ))) atTop ≤
      1 + 1 / ((p:ℝ)*((p:ℝ)-1)) := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpos : 0 < (p:ℝ)*((p:ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hu : IsBoundedUnder (· ≥ ·) atTop
      (avg F₀ h (fun E => (primeSelmerDimension p E : ℝ))) :=
    ⟨0,show ∀ᶠ X in atTop, 0 ≤ avg F₀ h (fun E => (primeSelmerDimension p E : ℝ)) X from
      Eventually.of_forall (fun X => by unfold avg; positivity)⟩
  have hv := ((ht.sub_const (p:ℝ)).div_const ((p:ℝ)*((p:ℝ)-1))).const_add 1
  rw [add_sub_cancel_left] at hv
  let g := avg F₀ h (fun E => (primeSelmerDimension p E : ℝ))
  let v := fun X => 1 + (selmerAverage F₀ h p X - (p:ℝ)) / ((p:ℝ)*((p:ℝ)-1))
  have hle : ∀ᶠ X in atTop, g X ≤ v X := by
    filter_upwards [hne] with X hX
    change mean (sample F₀ h X) (fun E => (primeSelmerDimension p E : ℝ)) ≤
      1 + (mean (sample F₀ h X) (selmerSize F₀ p) - (p:ℝ)) / ((p:ℝ)*((p:ℝ)-1))
    have hl := mean_mono (sample F₀ h X) (f:=fun E => (primeSelmerDimension p E : ℝ))
      (g:=fun E => 1 + (selmerSize F₀ p E - (p:ℝ)) / ((p:ℝ)*((p:ℝ)-1))) (fun E _ => by
        let : Finite (SelmerClasses (shortCurve E.out) p) := hfin E
        change _ ≤ 1 + ((Nat.card (SelmerClasses (shortCurve E.out) p):ℝ) - (p:ℝ)) / _
        rw [prime_selmer_card]
        push_cast
        rw [← sub_le_iff_le_add',le_div_iff₀ hpos]
        linarith [prime_rank_line p hp (primeSelmerDimension p E)])
    simpa only [mean_add,mean_div,mean_sub,mean_const _ hX] using hl

  refine ⟨hv.isBoundedUnder_le.mono_le hle,?_⟩
  rw [← hv.limsup_eq]
  exact limsup_le_limsup hle hu.isCoboundedUnder_le hv.isBoundedUnder_le

theorem mean_rank_bounds (hm : MeanGoal F₀) :
    ∃ h : FiniteCutoffs F₀,
      IsBoundedUnder (· ≤ ·) atTop (avg F₀ h (fun E => (primeSelmerDimension 2 E : ℝ))) ∧
      IsBoundedUnder (· ≤ ·) atTop (avg F₀ h (fun E => (primeSelmerDimension 3 E : ℝ))) ∧
      IsBoundedUnder (· ≤ ·) atTop (avg F₀ h (fun E => (@primeSelmerDimension K _ _ 5 ⟨by decide⟩ E : ℝ))) ∧
      IsBoundedUnder (· ≤ ·) atTop (rankAvg F₀ h) ∧
      limsup (avg F₀ h (fun E => (primeSelmerDimension 2 E : ℝ))) atTop ≤ 3/2 ∧
      limsup (avg F₀ h (fun E => (primeSelmerDimension 3 E : ℝ))) atTop ≤ 7/6 ∧
      limsup (avg F₀ h (fun E => (@primeSelmerDimension K _ _ 5 ⟨by decide⟩ E : ℝ))) atTop ≤ 21/20 ∧
      limsup (rankAvg F₀ h) atTop ≤ 21/20 ∧
      19/24 ≤ liminf (prob F₀ h (· ≤ 1)) atTop := by
  obtain ⟨h,hne,hfin,δ,hδ,h₂,h₃,_,h₅⟩ := hm
  have ht {p : ℕ} {r : ℝ} (he : ErrorAt F₀ h δ p r) :
      Tendsto (selmerAverage F₀ h p) atTop (𝓝 r) := by
    have hs : PowerZero (fun X => selmerAverage F₀ h p X - r) := ⟨δ,hδ,he⟩
    simpa only [sub_add_cancel,zero_add] using hs.tendsto.add_const r
  have hp (p : ℕ) [Fact p.Prime] (h₁ : 2 ≤ p) (h₂ : p ≤ 5)
      (he : ErrorAt F₀ h δ p ((p:ℝ)+1)) :=
    prime_rank_limsup hC negative h p hne (hfin p h₁ h₂) (ht he)
  have hMW := mordellWeil_actualMultiplication_of_two_selmer (K:=K) (hfin 2 (by decide) (by decide))
  have hs := selmerPointFamily_rank_bound (actualConductorData hC).candidateNorm negative hMW
    (fun E => actualDivisionPoint_small E 5 (by decide) (by decide)) (hfin 5 (by decide) (by decide))
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ha := absoluteLimits F₀ h (fun _ _ => 0) 0 hne
    (fun _ _ _ => ⟨le_rfl,zero_le_one⟩)
    (tendsto_const_nhds.congr (fun _ => by simp [weightAverage,mean]))
    (ht h₅) (tendsto_const_nhds.congr (fun _ => by simp [weightedSelmer,weightAverage,mean]))
    hs (by simp [weightAverage,mean])
  have h₂' := hp 2 (by decide) (by decide) (by norm_num; exact h₂)
  have h₃' := hp 3 (by decide) (by decide) (by norm_num; exact h₃)
  have h₅' := hp 5 (by decide) (by decide) (by norm_num; exact h₅)
  refine ⟨h,h₂'.1,h₃'.1,h₅'.1,rankAvg_bounded F₀ h (ht h₅) hs hne,?_,?_,?_,?_,?_⟩
  · apply le_trans h₂'.2
    norm_num
  · apply le_trans h₃'.2
    norm_num
  · apply le_trans h₅'.2
    norm_num
  · simpa using ha.1
  · simpa using ha.2.1

end SelmerRank.HigherRecord
