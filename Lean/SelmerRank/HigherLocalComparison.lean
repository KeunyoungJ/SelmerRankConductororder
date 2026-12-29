import SelmerRank.HigherWeilGeometricRank

/-! A marked divisor description of a soluble fiber gives the
division quotient and the stabilizer cardinality for the actual orbit
label used by the local disintegration. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherLocalComparison
open WeilPairAction HigherWeilNormalized HigherWeilOrbitAtlas HigherWeilIntegralWeight
open HigherWeilDisintegration HigherWeilLocalFactor

variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    (v : FinitePrime K)
variable (C : Chart (LocalField v) N G m n k d)
    (p : (Fin d → LocalField v) → (Fin 2 → LocalField v)) (S : Set (Fin d → LocalField v)) (r : ℕ) (z : (Fin 2 → LocalField v))

structure Marked (C : Chart (LocalField v) N G m n k d)
    (p : (Fin d → LocalField v) → (Fin 2 → LocalField v)) (S : Set (Fin d → LocalField v)) (r : ℕ) (z : (Fin 2 → LocalField v)) (E : Type) [AddCommGroup E] where
  model : E → (Fin d → LocalField v)
  mem : ∀ P, model P ∈ S ∧ p (model P) = z
  onto : ∀ x ∈ S, p x = z → ∃ P g, C.act g (model P) = x
  hom : ∀ P Q, Nonempty ({g : G // C.act g (model P) = model Q} ≃ {T : E // r • T = Q-P})

variable {E : Type} [AddCommGroup E]
variable (D : Marked v C p S r z E)

def pointOrbit (P : E) : HigherWeilGluing.fiber p (label v C) S z :=
  ⟨label v C (D.model P), D.model P, D.mem P, rfl⟩

theorem pointOrbit_eq (P Q : E) :
    pointOrbit v C p S r z D P = pointOrbit v C p S r z D Q ↔
      P-Q ∈ (nsmulAddMonoidHom (α:=E) r).range := by
  rw [Subtype.ext_iff]
  change label v C (D.model P) = label v C (D.model Q) ↔ _
  rw [label_eq]
  obtain ⟨e⟩ := D.hom Q P
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨(e ⟨g,hg⟩).val,(e ⟨g,hg⟩).property⟩
  · rintro ⟨T,hT⟩
    let g := e.symm ⟨T,hT⟩
    exact ⟨g.val,g.property⟩

def quotientToOrbit : DivisionQuotient E r → HigherWeilGluing.fiber p (label v C) S z :=
  Quotient.lift (pointOrbit v C p S r z D) fun P Q h =>
    (pointOrbit_eq v C p S r z D P Q).mpr (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h))

theorem bijective : Function.Bijective (quotientToOrbit v C p S r z D) := by
  constructor
  · intro P Q
    induction P using QuotientAddGroup.induction_on with
    | _ P =>
      induction Q using QuotientAddGroup.induction_on with
      | _ Q =>
        intro he
        exact QuotientAddGroup.eq_iff_sub_mem.mpr ((pointOrbit_eq v C p S r z D P Q).mp he)
  · rintro ⟨q,x,⟨hx,hz⟩,rfl⟩
    obtain ⟨P,g,hg⟩ := D.onto x hx hz
    exact ⟨QuotientAddGroup.mk P,Subtype.ext ((label_eq v C _ _).mpr ⟨g,hg⟩).symm⟩

include D in
theorem stabilizer (x : (Fin d → LocalField v)) (hx : x ∈ S) (hz : p x = z) :
    stab v C x = Nat.card {T : E // r • T = 0} := by
  let := C.action
  obtain ⟨P,g,hg⟩ := D.onto x hx hz
  obtain ⟨e⟩ := D.hom P P
  rw [sub_self] at e
  exact (Nat.card_congr (MulAction.stabilizerEquivStabilizer (g:=g)
    (a:=D.model P) hg.symm).toEquiv).symm.trans (Nat.card_congr e)

theorem comparison (B : Set (Fin 2 → LocalField v)) (hb : ∀ z ∈ B, regular z)
    (h : ∀ z (hz : z ∈ B), letI := quarticLocalShortCurve_elliptic v z (hb z hz)
      Nonempty (Marked v C p S r z (quarticLocalShortCurve v z).toAffine.Point)) :
    Comparison v C p S r B := by
  intro z hz
  let := quarticLocalShortCurve_elliptic v z (hb z hz)
  obtain ⟨D⟩ := h z hz
  exact ⟨hb z hz, Nat.card_congr (Equiv.ofBijective _
    (bijective v C p S r z D)).symm, fun x hx he => stabilizer v C p S r z D x hx he⟩

end SelmerRank.HigherLocalComparison
