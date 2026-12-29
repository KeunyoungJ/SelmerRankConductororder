import SelmerRank.LocalQuotientDensity

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def localPairCongruent (v : FinitePrime K) (n : ℕ)
    (p q : LocalIntegers v × LocalIntegers v) : Prop :=
  p.1-q.1 ∈ localResidueIdeal v n ∧ p.2-q.2 ∈ localResidueIdeal v n

theorem localPairCongruent_iff (v : FinitePrime K) (n : ℕ)
    (p q : LocalIntegers v × LocalIntegers v) :
    localPairCongruent v n p q ↔
      (Ideal.Quotient.mk (localResidueIdeal v n) p.1,Ideal.Quotient.mk (localResidueIdeal v n) p.2) =
      (Ideal.Quotient.mk (localResidueIdeal v n) q.1,Ideal.Quotient.mk (localResidueIdeal v n) q.2) := by
  rw [localPairCongruent,Prod.mk.injEq,Ideal.Quotient.eq,Ideal.Quotient.eq]

theorem localPairCongruent_refl (v : FinitePrime K) (n : ℕ)
    (p : LocalIntegers v × LocalIntegers v) : localPairCongruent v n p p :=
  (localPairCongruent_iff v n p p).mpr rfl

theorem localPairCongruent_symm {v : FinitePrime K} {n : ℕ}
    {p q : LocalIntegers v × LocalIntegers v} (h : localPairCongruent v n p q) :
    localPairCongruent v n q p :=
  (localPairCongruent_iff v n q p).mpr ((localPairCongruent_iff v n p q).mp h).symm

theorem localPairCongruent_trans {v : FinitePrime K} {n : ℕ}
    {p q r : LocalIntegers v × LocalIntegers v}
    (h : localPairCongruent v n p q) (h' : localPairCongruent v n q r) :
    localPairCongruent v n p r :=
  (localPairCongruent_iff v n p r).mpr
    (((localPairCongruent_iff v n p q).mp h).trans ((localPairCongruent_iff v n q r).mp h'))

theorem localPairCongruent_mono {v : FinitePrime K} {n m : ℕ} (h : n ≤ m)
    {p q : LocalIntegers v × LocalIntegers v} (hc : localPairCongruent v m p q) :
    localPairCongruent v n p q :=
  ⟨localResidueIdeal_mono v h hc.1,localResidueIdeal_mono v h hc.2⟩

theorem localPairCongruence_open (v : FinitePrime K) (n : ℕ)
    (p : LocalIntegers v × LocalIntegers v) :
    IsOpen {q | localPairCongruent v n q p} := by
  have he : {q | localPairCongruent v n q p} =
      (Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {Ideal.Quotient.mk _ p.1}) ×ˢ
      (Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹' {Ideal.Quotient.mk _ p.2}) := by
    ext q
    change localPairCongruent v n q p ↔ _
    rw [localPairCongruent_iff]
    simp
  rw [he]
  exact (localResidue_fiber_open v n _).prod (localResidue_fiber_open v n _)

theorem localForm_congruent {v : FinitePrime K} {n : ℕ}
    {p q : LocalIntegers v × LocalIntegers v} (h : localPairCongruent v n p q) :
    localForm v p-localForm v q ∈ localResidueIdeal v n := by
  have ha := Ideal.Quotient.eq.mpr h.1
  have hb := Ideal.Quotient.eq.mpr h.2
  apply Ideal.Quotient.eq.mp
  simp [localForm,ha,hb]

theorem localDiscriminant_congruent {v : FinitePrime K} {n : ℕ}
    {p q : LocalIntegers v × LocalIntegers v} (h : localPairCongruent v n p q) :
    localDiscriminant v p-localDiscriminant v q ∈ localResidueIdeal v n := by
  have hf := Ideal.Quotient.eq.mpr (localForm_congruent h)
  apply Ideal.Quotient.eq.mp
  simp [localDiscriminant,hf]

theorem localResidueIdeal_congruent {v : FinitePrime K} {n m : ℕ}
    {a b : LocalIntegers v} (hn : n ≤ m) (h : a-b ∈ localResidueIdeal v m) :
    a ∈ localResidueIdeal v n ↔ b ∈ localResidueIdeal v n := by
  have hh := Ideal.Quotient.eq.mpr (localResidueIdeal_mono v hn h)
  rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,hh]

theorem localPrimitive_congruent {v : FinitePrime K} {n : ℕ}
    {p q : LocalIntegers v × LocalIntegers v} (hn : 6 ≤ n) (h : localPairCongruent v n p q) :
    localPrimitive v p ↔ localPrimitive v q := by
  unfold localPrimitive
  rw [localResidueIdeal_congruent (show 4 ≤ n by omega) h.1,
    localResidueIdeal_congruent hn h.2]

/-- Compact subsets of the actual local pair space admit a single
residue precision for data locally constant in the residue topology. -/
theorem uniformLocalCongruence {ι : Type} (v : FinitePrime K)
    (A : Set (LocalIntegers v × LocalIntegers v)) (hA : IsCompact A)
    (f : LocalIntegers v × LocalIntegers v → ι)
    (h : ∀ p ∈ A, ∃ n, ∀ q ∈ A, localPairCongruent v n p q → f p = f q) :
    ∃ n, ∀ p ∈ A, ∀ q ∈ A, localPairCongruent v n p q → f p = f q := by
  let N (p : A) := (h p.val p.property).choose
  let U (p : A) := {q | localPairCongruent v (N p) q p}
  obtain ⟨T,hT⟩ := hA.elim_finite_subcover U (fun p => localPairCongruence_open v _ _)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p,hp⟩,localPairCongruent_refl v _ _⟩)
  refine ⟨T.sup N,?_⟩
  intro p hp q hq hpq
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hT hp)
  obtain ⟨hTa,hpa⟩ := Set.mem_iUnion.mp ha
  have hNa : N a ≤ T.sup N := Finset.le_sup hTa
  have hqa := localPairCongruent_trans (localPairCongruent_symm (localPairCongruent_mono hNa hpq)) hpa
  have hconst := (h a.val a.property).choose_spec
  exact (hconst p hp (localPairCongruent_symm hpa)).symm.trans (hconst q hq (localPairCongruent_symm hqa))

/-- A bounded discriminant-order region, including primitivity, is compact. -/
def localDiscBoundRegion (v : FinitePrime K) (L : ℕ) : Set (LocalIntegers v × LocalIntegers v) :=
  {p | localPrimitive v p ∧ localDiscriminant v p ∉ localResidueIdeal v (L+1)}

theorem localDiscBoundRegion_compact (v : FinitePrime K) (L : ℕ) :
    IsCompact (localDiscBoundRegion v L) := by
  apply IsClosed.isCompact
  have hp : IsClosed {p | localPrimitive v p} :=
    ((localResidueIdeal_open v 4).isClosed_compl.preimage continuous_fst).union
      ((localResidueIdeal_open v 6).isClosed_compl.preimage continuous_snd)
  exact hp.inter ((localResidueIdeal_open v (L+1)).isClosed_compl.preimage (localDiscriminant_continuous v))

theorem localDiscBoundRegion_nonsingular (v : FinitePrime K) (L : ℕ)
    (p : LocalIntegers v × LocalIntegers v) (hp : p ∈ localDiscBoundRegion v L) :
    localForm v p ≠ 0 := by
  intro h
  exact hp.2 (by simp [localDiscriminant,h])

end SelmerRank
