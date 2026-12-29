import SelmerRank.HigherSiegelSummation
import SelmerRank.HigherSiegelGrid
import SelmerRank.CuspTorusTruncation

/-! Summing the cusp bounds over the dyadic covering without discarding
the full saving on the large simple root. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField NumberField.mixedEmbedding Set MeasureTheory
open scoped Classical BigOperators ENNReal NumberField
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] {D : CuspData} {r scale : ℕ}

def radii (z : ℝ) (b : Fin r → ℕ) : Fin r → ℝ := fun j => Real.exp (z*b j)

def rootLog (D : CuspData) (scale : ℕ) (s : Fin r → ℝ) :=
  ∑ j ∈ Finset.range D.roots.length, logWeight r scale (cuspLogCoordinates s) (D.roots.getD j [])

def gain (D : CuspData) (scale : ℕ) (s : Fin r → ℝ) (t c : ℝ) :=
  Real.exp ((∑ i ∈ D.coords \ forcedZeroSet D r scale (cuspLogCoordinates s) t c,
    cuspCoordinateLogSize D r scale s t i) - rootLog D scale s)

def constant (K : Type) [Field K] [NumberField K] (D : CuspData) (c : ℝ) :=
  cuspCoordinateConstant K c ^ D.coords.card

def Valid (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) (t c : ℝ)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ) (S : Finset (CuspVector D K)) : Prop :=
  (∀ x ∈ S, ∀ i, (a i:K)*x i ∈ ((I i).val:NFFractionalIdeal K) ∧
    ‖mixedEmbedding K ((a i:K)*x i)‖ ≤
      Real.exp ((cuspCoordinateLogSize D r scale s t i.val-c)/(Module.finrank ℚ K:ℝ))) ∧
  (∀ x ∈ S, ∀ U : Finset ℕ, (∀ i : D.coords, i.val ∈ U → x i=0) →
      ∀ b ∈ D.forbidden, ¬ b ⊆ U)

theorem packing (s : Fin r → ℝ) (t c : ℝ) (hc : c ≤ 0)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ) (S : Finset (CuspVector D K))
    (hS : Valid D r scale s t c I a S) :
    (S.card:ℝ) * Real.exp (-rootLog D scale s) ≤ constant K D c * gain D scale s t c := by
  have h := cuspLattice_cardDensity_bound D r scale s t c hc I a S hS.1
  unfold cuspRootDensity cuspBoxDensity at h
  rw [←mul_assoc,←mul_assoc] at h
  exact le_of_mul_le_mul_right h (cuspLogHaarFactor_pos s)

theorem allowed (s : Fin r → ℝ) (t c : ℝ)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ) (S : Finset (CuspVector D K))
    (hS : Valid D r scale s t c I a S) (hne : S.Nonempty) :
    ∀ b ∈ D.forbidden, ¬ b ⊆ forcedZeroSet D r scale (cuspLogCoordinates s) t c := by
  obtain ⟨x,hx⟩ := hne
  exact hS.2 x hx _ fun i hi => cuspCoordinate_forced_zero D r scale s t c I a x i
    (hS.1 x hx i).1 (hS.1 x hx i).2 hi

theorem log_sum (z : ℝ) (b : Fin r → ℕ) :
    ∑ i ∈ Finset.range r, cuspLogCoordinates (radii z b) i = z * ∑ i, (b i:ℝ) := by
  rw [cuspLogCoordinates_sum,Finset.mul_sum]
  simp [radii]

theorem gain_bound (hr : 0 < r) (hscale : 0 < scale) (hD : D.TorusCompatible r scale)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (z t c ε : ℝ) (hz : 0 < z) (ht : 0 ≤ t) (hc : c ≤ 0) (he : ε ≤ 1/10)
    (b : Fin r → ℕ)
    (h : ∀ w ∈ D.forbidden, ¬ w ⊆ forcedZeroSet D r scale (cuspLogCoordinates (radii z b)) t c) :
    gain D scale (radii z b) t c ≤
      Real.exp ((D.coords.card:ℝ)*t) * decay z b +
      Real.exp ((D.coords.card:ℝ)*(t-c)-ε*t) * decay (z/(2*r)) b := by
  let s := radii z b
  have hs (i : Fin r) : 1 ≤ s i := Real.one_le_exp (mul_nonneg hz.le (Nat.cast_nonneg _))
  have hx := cuspLogCoordinates_nonneg s hs
  have hw : 0 < (r:ℝ) := by exact_mod_cast hr
  by_cases hU : forcedZeroSet D r scale (cuspLogCoordinates s) t c = ∅
  · apply le_add_of_le_of_nonneg _ (by unfold decay; positivity)
    unfold gain rootLog cuspCoordinateLogSize
    rw [hU,Finset.sdiff_empty,decay,←Real.exp_add,Real.exp_le_exp]
    have hh := cuspLogNoZero_bound hD hscale _ hx t
    rw [show s = radii z b from rfl,log_sum] at hh
    linarith
  · apply le_add_of_nonneg_of_le (by unfold decay; positivity)
    obtain ⟨k,hk,hmax⟩ := cuspLogCoordinates_max hr s
    have hh := cuspForcedZero_bound_of_assignment hr hscale hD assign _ hx k hk hmax t c hc
      (Finset.nonempty_iff_ne_empty.mpr hU) h
    rw [show s = radii z b from rfl,log_sum] at hh
    unfold gain rootLog cuspCoordinateLogSize
    rw [decay,←Real.exp_add]
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_mul,div_mul_eq_mul_div]
    nlinarith

def large (z x : ℝ) (b : Fin r → ℕ) := ∃ i, x < z*b i

def errorConstant (D : CuspData) (r : ℕ) (z c : ℝ) : ℝ :=
  (r:ℝ) * (1-Real.exp (-z))⁻¹ ^ r +
    Real.exp (-(D.coords.card:ℝ)*c) * (1-Real.exp (-(z/(2*r))))⁻¹ ^ r

theorem sum_bound (hr : 0 < r) (D : CuspData) (z t c ε : ℝ) (hz : 0 < z)
    (T : Finset (Fin r → ℕ)) (hT : ∀ b ∈ T, large z (ε*t) b) :
    (∑ b ∈ T, (Real.exp ((D.coords.card:ℝ)*t) * decay z b +
        Real.exp ((D.coords.card:ℝ)*(t-c)-ε*t) * decay (z/(2*r)) b)) ≤
      errorConstant D r z c * Real.exp (((D.coords.card:ℝ)-ε)*t) := by
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (tail z hz _ T hT) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (total _ (by positivity) T) (Real.exp_pos _).le)).trans_eq ?_
  unfold errorConstant
  rw [show (D.coords.card:ℝ)*(t-c)-ε*t = -(D.coords.card:ℝ)*c + ((D.coords.card:ℝ)-ε)*t by ring,
    Real.exp_add,show ((D.coords.card:ℝ)-ε)*t = (D.coords.card:ℝ)*t + -(ε*t) by ring,Real.exp_add]
  ring

variable {G : Type} [MeasurableSpace G] (μ : Measure G)

theorem tail_integral (hr : 0 < r) (hscale : 0 < scale) (hD : D.TorusCompatible r scale)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (z t c ε V : ℝ) (hz : 0 < z) (ht : 0 ≤ t) (hc : c ≤ 0) (he : ε ≤ 1/10) (hV : 0 ≤ V)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ)
    (A : (Fin r → ℕ) → Set G) (f : G → ℝ≥0∞)
    (hvol : ∀ b, μ (A b) ≤ ENNReal.ofReal (V * Real.exp (-rootLog D scale (radii z b))))
    (hcnt : ∀ b, ∃ S : Finset (CuspVector D K), Valid D r scale (radii z b) t c I a S ∧
      ∀ g ∈ A b, f g ≤ S.card) :
    (∫⁻ g in ⋃ b : {b : Fin r → ℕ // large z (ε*t) b}, A b.val, f g ∂μ) ≤
      ENNReal.ofReal (V * constant K D c * errorConstant D r z c *
        Real.exp (((D.coords.card:ℝ)-ε)*t)) := by
  let w := fun b : Fin r → ℕ => Real.exp ((D.coords.card:ℝ)*t) * decay z b +
        Real.exp ((D.coords.card:ℝ)*(t-c)-ε*t) * decay (z/(2*r)) b
  have hw (b : Fin r → ℕ) : 0 ≤ w b := by unfold w decay; positivity
  have hC : 0 ≤ constant K D c :=
    pow_nonneg (zero_le_one.trans (cuspCoordinateConstant_one_le c hc)) _
  have hp (b : Fin r → ℕ) : (∫⁻ g in A b, f g ∂μ) ≤ ENNReal.ofReal (V * constant K D c * w b) := by
    obtain ⟨S,hS,hf⟩ := hcnt b
    refine (setLIntegral_mono measurable_const hf).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right (hvol b) _).trans ?_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (S.card:ℝ),mul_assoc,mul_comm _ (S.card:ℝ),mul_assoc V (constant K D c)]
    apply mul_le_mul_of_nonneg_left _ hV
    by_cases h : S.Nonempty
    · exact (packing _ _ _ hc I a S hS).trans (mul_le_mul_of_nonneg_left
        (gain_bound hr hscale hD assign z t c ε hz ht hc he b (allowed _ _ _ I a S hS h)) hC)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg hC (hw _)
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  refine (Finset.sum_le_sum fun b _ => hp b.val).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (mul_nonneg hV hC) (hw _)),
    ←Finset.mul_sum,mul_assoc (V * constant K D c)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hV hC)
  rw [←Finset.sum_image (f:=w) (g:=Subtype.val) Subtype.val_injective.injOn]
  exact sum_bound hr D z t c ε hz _ (by
    intro b hb
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
    exact q.property)

end SelmerRank.HigherSiegel
