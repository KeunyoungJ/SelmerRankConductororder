import SelmerRank.CuspWeightBounds

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical BigOperators NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

abbrev CuspVector (D : CuspData) (K : Type) := ↥D.coords → K

/-- The product of the actual positive-root Haar factor and the
logarithmic change-of-variables Jacobian. -/
def cuspRootDensity (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) : ℝ :=
  Real.exp (-(∑ j ∈ Finset.range D.roots.length,
    logWeight r scale (cuspLogCoordinates s) (D.roots.getD j [])))*cuspLogHaarFactor s

theorem cuspRootDensity_pos (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) :
    0<cuspRootDensity D r scale s := mul_pos (Real.exp_pos _) (cuspLogHaarFactor_pos s)

def cuspCoordinateLogSize (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) (t : ℝ) (i : ℕ) :=
  t+logWeight r scale (cuspLogCoordinates s) (D.weights.getD i [])

theorem cuspLogSize_sum_nonzero (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) (t c : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : D.coords => c≤cuspCoordinateLogSize D r scale s t i.val),
        cuspCoordinateLogSize D r scale s t i.val) =
      ∑ i ∈ D.coords \ forcedZeroSet D r scale (cuspLogCoordinates s) t c,
        cuspCoordinateLogSize D r scale s t i := by
  rw [Finset.sum_filter]
  have he : D.coords \ forcedZeroSet D r scale (cuspLogCoordinates s) t c =
      D.coords.filter (fun i => c≤cuspCoordinateLogSize D r scale s t i) := by
    ext i
    by_cases hi : i ∈ D.coords <;> simp [forcedZeroSet,cuspCoordinateLogSize,Finset.mem_sdiff,not_lt,hi]
  rw [he,Finset.sum_filter]
  exact Finset.sum_attach D.coords (fun i => if c≤cuspCoordinateLogSize D r scale s t i then cuspCoordinateLogSize D r scale s t i else (0:ℝ))

/-- Every coordinate below the cutoff vanishes, as a statement on the
original vector with its fixed denominator clearing. -/
theorem cuspCoordinate_forced_zero (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) (t c : ℝ)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ)
    (x : CuspVector D K) (i : D.coords)
    (hx : (a i:K)*x i ∈ ((I i).val:NFFractionalIdeal K))
    (hn : ‖mixedEmbedding K ((a i:K)*x i)‖ ≤
      Real.exp ((cuspCoordinateLogSize D r scale s t i.val-c)/(Module.finrank ℚ K:ℝ)))
    (hz : i.val ∈ forcedZeroSet D r scale (cuspLogCoordinates s) t c) :
    x i=0 := by
  have hlt : cuspCoordinateLogSize D r scale s t i.val<c := (Finset.mem_filter.mp hz).2
  have hN : (0:ℝ)<Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hn' : ‖mixedEmbedding K ((a i:K)*x i)‖<1 :=
    hn.trans_lt (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hlt) hN))
  exact (mul_eq_zero.mp (integralCoordinate_small_zero (I i) _ hx hn')).resolve_left (a i).ne_zero

/-- The actual number-field lattice sample gives the analytic box
density with the dimension n accounted for by the coordinate packing. -/
theorem cuspLattice_cardDensity_bound (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) (t c : ℝ) (hc : c≤0)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ) (S : Finset (CuspVector D K))
    (hS : ∀ x ∈ S, ∀ i, (a i:K)*x i ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K ((a i:K)*x i)‖≤
        Real.exp ((cuspCoordinateLogSize D r scale s t i.val-c)/(Module.finrank ℚ K:ℝ))) :
    (S.card:ℝ)*cuspRootDensity D r scale s ≤
      (cuspCoordinateConstant K c)^D.coords.card*cuspBoxDensity D r scale s t c := by
  have h := cuspCoordinatePacking_bound S I a (fun i : D.coords => cuspCoordinateLogSize D r scale s t i.val) c hc hS
  rw [cuspLogSize_sum_nonzero,Fintype.card_coe] at h
  refine (mul_le_mul_of_nonneg_right h (cuspRootDensity_pos D r scale s).le).trans_eq ?_
  unfold cuspBoxDensity cuspRootDensity cuspCoordinateLogSize
  rw [sub_eq_add_neg,Real.exp_add]
  ring

def cuspWeightedTailDensity (D : CuspData) (r scale : ℕ) (t ε : ℝ)
    (S : (Fin r → ℝ) → Finset (CuspVector D K))
    (w : (Fin r → ℝ) → CuspVector D K → ℝ) (s : Fin r → ℝ) : ℝ :=
  (cuspTorusTail r (Real.exp (ε*t))).indicator
    (fun s => (∑ x ∈ S s,w s x)*cuspRootDensity D r scale s) s

/-- Actual weighted lattice samples in the torus cusp. The geometry
condition is the nonvanishing of at least one coordinate in each
forbidden pattern for every sampled vector. -/
theorem cuspWeightedLatticeTail_bound {D : CuspData} {r scale : ℕ}
    (hr : 0<r) (hscale : 0<scale) (hD : D.TorusCompatible r scale)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (t c ε : ℝ) (ht : 0≤t) (hc : c≤0) (hε : 0<ε) (hε' : ε≤1/10)
    (I : D.coords → IntegralContent K) (a : D.coords → Kˣ)
    (S : (Fin r → ℝ) → Finset (CuspVector D K))
    (w : (Fin r → ℝ) → CuspVector D K → ℝ)
    (hf : AEStronglyMeasurable (cuspWeightedTailDensity D r scale t ε S w) (cuspTorusMeasure r))
    (hS : ∀ s x, x ∈ S s → ∀ i, (a i:K)*x i ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K ((a i:K)*x i)‖≤
        Real.exp ((cuspCoordinateLogSize D r scale s t i.val-c)/(Module.finrank ℚ K:ℝ)))
    (hw : ∀ s x, x ∈ S s → 0≤w s x ∧ w s x≤1)
    (hgood : ∀ s x, x ∈ S s → ∀ b ∈ D.forbidden, ¬ (∀ i : D.coords, i.val ∈ b → x i=0)) :
    Integrable (cuspWeightedTailDensity D r scale t ε S w) (cuspTorusMeasure r) ∧
      (∫ s, cuspWeightedTailDensity D r scale t ε S w s ∂cuspTorusMeasure r) ≤
        (cuspCoordinateConstant K c)^D.coords.card*
          ((r:ℝ)+Real.exp (-(D.coords.card:ℝ)*c)*(2*(r:ℝ))^r) *
          Real.exp (((D.coords.card:ℝ)-ε)*t) := by
  apply cuspTail_bound_of_boxDensity hr hscale hD assign t c ε _ ht hc hε hε'
    (pow_nonneg (zero_le_one.trans (cuspCoordinateConstant_one_le c hc)) _) _ hf
  apply Filter.Eventually.of_forall
  intro s
  have hn : 0≤∑ x ∈ S s,w s x := Finset.sum_nonneg (fun x hx => (hw s x hx).1)
  have hcard : (∑ x ∈ S s,w s x)≤(S s).card := by
    calc
      _ ≤ ∑ x ∈ S s,(1:ℝ) := Finset.sum_le_sum (fun x hx => (hw s x hx).2)
      _ = _ := by simp
  unfold cuspWeightedTailDensity
  by_cases htail : s ∈ cuspTorusTail r (Real.exp (ε*t))
  · rw [indicator_of_mem htail]
    refine ⟨mul_nonneg hn (cuspRootDensity_pos D r scale s).le,
      (mul_le_mul_of_nonneg_right hcard (cuspRootDensity_pos D r scale s).le).trans
        (cuspLattice_cardDensity_bound D r scale s t c hc I a (S s) (hS s)),?_⟩
    intro hf₀
    refine ⟨htail,?_⟩
    have hs : (S s).Nonempty := by
      by_contra he
      have he' := Finset.not_nonempty_iff_eq_empty.mp he
      simp [he'] at hf₀
    obtain ⟨x,hx⟩ := hs
    intro b hb hsub
    apply hgood s x hx b hb
    intro i hi
    exact cuspCoordinate_forced_zero D r scale s t c I a x i (hS s x hx i).1 (hS s x hx i).2 (hsub hi)
  · rw [indicator_of_notMem htail]
    refine ⟨le_rfl,mul_nonneg (pow_nonneg (zero_le_one.trans (cuspCoordinateConstant_one_le c hc)) _)
      (cuspBoxDensity_nonneg D r scale s t c),fun hn => (hn rfl).elim⟩

end SelmerRank
