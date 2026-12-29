import SelmerRank.QuarticIntegralRecordCount
import SelmerRank.QuarticDiscSupport
import SelmerRank.RepresentationCosetProductBound

/-! The support is fixed by the invariant
pair. Only the subset on which the smoothness test is dropped varies.
The quotient forgets the subset, so overlapping records only give an upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticRecords
variable {K : Type} [Field K] [NumberField K]

def fiberOrder (A B : K) (v : FinitePrime K) : ℕ :=
  (coeffOrder v (trivialQuartic A B).discInvariant).toNat

theorem record_order {A B : K} {S T : Finset (FinitePrime K)}
    (f : QuarticRecordModel A B S T) (v : FinitePrime K) :
    quarticLocalDiscOrder f.val.val v (f.property v).choose = fiberOrder A B v := by
  have ha : -f.val.val.I / 48 = A := f.val.property.1
  have hb : -f.val.val.J / 1728 = B := f.val.property.2.1
  have hi : f.val.val.I = -48*A := by
    linear_combination -((div_eq_iff (by norm_num : (48:K) ≠ 0)).mp ha)
  have hj : f.val.val.J = -1728*B := by
    linear_combination -((div_eq_iff (by norm_num : (1728:K) ≠ 0)).mp hb)
  have hd : f.val.val.discInvariant = (trivialQuartic A B).discInvariant := by
    rw [BinaryQuartic.discInvariant, BinaryQuartic.discInvariant, hi, hj,
      (trivialQuartic_invariants A B).1, (trivialQuartic_invariants A B).2]
  have h := quarticLocalDiscOrder_eq_coeffOrder f.val.val f.val.property.2.2 v (f.property v).choose
  rw [hd] at h
  rw [fiberOrder, ← h, Int.toNat_natCast]

def records (A B : K) (S : Finset (FinitePrime K)) (L : ℝ) :=
  S.powerset.filter fun T => (∀ v ∈ S \ T, (6 : 𝓞 K) ∉ v.asIdeal) ∧
    (∏ v ∈ T, primeNorm v ^ fiberOrder A B v) ≤ L

abbrev SmallModel (A B : K) (S : Finset (FinitePrime K)) (L : ℝ) :=
  {f : quarticInvariantFiber A B // ∃ T ∈ records A B S L, quarticIntegralRecord S T f.val}

def smallRel (A B : K) (S : Finset (FinitePrime K)) (L : ℝ) : Setoid (SmallModel A B S L) :=
  Setoid.comap (fun f => f.val.val)
    (MulAction.orbitRel (globalQuarticIntegralSubgroup K) (BinaryQuartic K))

abbrev SmallOrbits (A B : K) (S : Finset (FinitePrime K)) (L : ℝ) :=
  Quotient (smallRel A B S L)

abbrev Tagged (A B : K) (S : Finset (FinitePrime K)) (L : ℝ) :=
  Σ t : ↥(records A B S L), QuarticRecordOrbitQuotient A B S t.val

def forgetRecord {A B : K} {S : Finset (FinitePrime K)} {L : ℝ}
    (p : Tagged A B S L) : SmallOrbits A B S L :=
  Quotient.map (fun f => ⟨f.val, p.1.val, p.1.property, f.property⟩)
    (fun _ _ h => h) p.2

theorem forgetRecord_surjective (A B : K) (S : Finset (FinitePrime K)) (L : ℝ) :
    Function.Surjective (forgetRecord (A:=A) (B:=B) (S:=S) (L:=L)) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ f =>
    obtain ⟨T,hT,hf⟩ := f.property
    exact ⟨⟨⟨T,hT⟩, Quotient.mk _ ⟨f.val,hf⟩⟩, rfl⟩

/-- Uniform in the invariant pair and the two norm budgets. No choice of
a canonical record for an orbit or of an integral base section is needed. -/
theorem quarticSmallOrbits_bound (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (A B : K) (_hn : (trivialQuartic A B).nonsingular)
      (S : Finset (FinitePrime K)) (_hs : ∀ v ∉ S, fiberOrder A B v = 0)
      (L Z : ℝ), 0 ≤ L → primeSetNorm S ≤ Z →
      Finite (SmallOrbits A B S L) ∧
        (Nat.card (SmallOrbits A B S L) : ℝ) ≤ c * L^5 * Z^ε := by
  obtain ⟨c,hc,hrec⟩ := quarticIntegralRecord_count (K:=K) C hf (ε/2) (by positivity)
  obtain ⟨d,hd,hsub⟩ := const_pow_primeSet_small_exponent (K:=K) 2 (ε/2) (by positivity)
  refine ⟨d*c, by positivity, ?_⟩
  intro A B hn S hs L Z hL hZ
  have hp : 0 < Z := (primeSetNorm_pos S).trans_le hZ
  let R := records A B S L
  let Q (t : ↥R) := QuarticRecordOrbitQuotient A B S t.val
  have hq (t : ↥R) : Finite (Q t) ∧ (Nat.card (Q t) : ℝ) ≤ c*L^5*Z^(ε/2) := by
    obtain ⟨ht,htame,hprod⟩ := Finset.mem_filter.mp t.property
    refine hrec A B hn S t.val (fun f v hv => by rw [record_order, hs v hv])
      htame L Z hL (fun f => ?_) hZ
    rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp ht)]
    simpa only [record_order] using hprod
  have hr : (R.card : ℝ) ≤ d*Z^(ε/2) := by
    have h := Finset.card_le_card (show R ⊆ S.powerset from Finset.filter_subset _ _)
    rw [Finset.card_powerset] at h
    calc
      _ ≤ (2:ℝ)^S.card := by exact_mod_cast h
      _ ≤ d*(primeSetNorm S)^(ε/2) := by simpa using hsub S
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (primeSetNorm_pos S).le hZ (by positivity)) hd.le
  let (t : ↥R) : Fintype (Q t) := @Fintype.ofFinite _ (hq t).1
  have hsur := forgetRecord_surjective A B S L
  refine ⟨Finite.of_surjective _ hsur, ?_⟩
  have hle := Nat.card_le_card_of_surjective _ hsur
  change Nat.card (SmallOrbits A B S L) ≤ Nat.card (Sigma Q) at hle
  rw [Nat.card_eq_fintype_card (α:=Sigma Q), Fintype.card_sigma] at hle
  calc
    _ ≤ ∑ t : ↥R, (Fintype.card (Q t) : ℝ) := by exact_mod_cast hle
    _ ≤ ∑ _ : ↥R, c*L^5*Z^(ε/2) := Finset.sum_le_sum fun t _ => by
      rw [← Nat.card_eq_fintype_card]
      exact (hq t).2
    _ = (R.card:ℝ)*(c*L^5*Z^(ε/2)) := by simp
    _ ≤ (d*Z^(ε/2))*(c*L^5*Z^(ε/2)) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = d*c*L^5*Z^ε := by
      rw [show (d*Z^(ε/2))*(c*L^5*Z^(ε/2)) = d*c*L^5*(Z^(ε/2)*Z^(ε/2)) by ring,
        ← Real.rpow_add hp, show ε/2+ε/2=ε by ring]

end SelmerRank.QuarticRecords
