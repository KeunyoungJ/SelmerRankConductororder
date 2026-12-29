import SelmerRank.AdelicStabilizerMass

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open MulAction
open scoped Classical BigOperators

namespace SelmerRank
variable {G L X V ι : Type} [Group G] [Group L] [MulAction G X] [MulAction L V]
variable (φ : G→*L) (U : Subgroup L) (f : X) (j : X→V) (P : V→Prop)
variable (hP : ∀ u∈U,∀ x,P (u • x)↔P x)
variable (hj : ∀ g x,j (g • x)=φ g • j x)
variable (β : ι→L)
variable (cover : ∀ l : L,∃ i : ι,∃ u : U,∃ g : G,l=(u:L)*β i*φ g)
variable (unique : ∀ i i' : ι,(∃ u : U,∃ g : G,β i'=(u:L)*β i*φ g)→i=i')

abbrev BetaIntegralOrbits :=
  Σ i : ι,IntegralOrbitQuotient (betaSubgroup φ U (β i)) f (fun x=>P (β i • j x))

def betaIntegralOrbitEquiv :
    letI := admissibleCosetAction φ U f j P hj
    BetaIntegralOrbits φ U f j P β ≃
      Quotient (orbitRel (stabilizer G f)ᵐᵒᵖ (AdmissibleCoset U f j P)) := by
  letI := admissibleCosetAction φ U f j P hj
  let e := Equiv.ofBijective (fun q : BetaIntegralOrbits φ U f j P β=>
    betaMap φ U f j P hj β q.1 q.2)
    (betaMap_bijective φ U f j P hP hj β cover unique)
  exact e.trans (adelicCosetOrbitEquiv φ U f j P hj).symm

def betaAdmissibleCoset (q : BetaIntegralOrbits φ U f j P β) : AdmissibleCoset U f j P :=
  let a := integralOrbitRepresentative (betaSubgroup φ U (β q.1)) f
    (fun x=>P (β q.1 • j x)) q.2
  admissibleCosetMk U f j P (β q.1*φ a) (by
    rw [mul_smul,←hj,integralOrbitRepresentative_spec]
    exact q.2.out.property.2)

theorem betaIntegralOrbitEquiv_spec (q : BetaIntegralOrbits φ U f j P β) :
    letI := admissibleCosetAction φ U f j P hj
    betaIntegralOrbitEquiv φ U f j P hP hj β cover unique q =
      Quotient.mk _ (betaAdmissibleCoset φ U f j P hj β q) := by
  let := admissibleCosetAction φ U f j P hj
  apply (adelicCosetOrbitEquiv φ U f j P hj).injective
  rw [show (adelicCosetOrbitEquiv φ U f j P hj)
    (betaIntegralOrbitEquiv φ U f j P hP hj β cover unique q)=
    betaMap φ U f j P hj β q.1 q.2 from by
      unfold betaIntegralOrbitEquiv
      rw [Equiv.trans_apply,Equiv.apply_symm_apply]
      rfl]
  rfl

include hP hj cover unique in
/-- H ar193: the finite adelic multiplicity is the number of admissible
cosets divided by the rational stabilizer cardinal. Each summand uses
the actual arithmetic stabilizer of the rational model. -/
theorem betaIntegralOrbit_mass [Finite (stabilizer G f)] [Finite (AdmissibleCoset U f j P)] :
    ∃ hfin : Finite (BetaIntegralOrbits φ U f j P β),
      letI : Finite (BetaIntegralOrbits φ U f j P β) := hfin
      letI : Fintype (BetaIntegralOrbits φ U f j P β) := Fintype.ofFinite _
      ∑ q : BetaIntegralOrbits φ U f j P β,
        (1:ℝ)/Nat.card (stabilizer (betaSubgroup φ U (β q.1)) q.2.out.val) =
        (Nat.card (AdmissibleCoset U f j P):ℝ)/Nat.card (stabilizer G f) := by
  let := admissibleCosetAction φ U f j P hj
  let H := (stabilizer G f)ᵐᵒᵖ
  let : Finite H := Finite.of_equiv (stabilizer G f) MulOpposite.opEquiv
  let J := AdmissibleCoset U f j P
  let Q := Quotient (orbitRel H J)
  let E := betaIntegralOrbitEquiv φ U f j P hP hj β cover unique
  let hfin : Finite (BetaIntegralOrbits φ U f j P β) := Finite.of_equiv Q E.symm
  refine ⟨hfin,?_⟩
  let := hfin
  let : Fintype (BetaIntegralOrbits φ U f j P β) := Fintype.ofFinite _
  let : Fintype Q := Fintype.ofFinite _
  have hcard (q : BetaIntegralOrbits φ U f j P β) :
      Nat.card (stabilizer H (E q).out)=
        Nat.card (stabilizer (betaSubgroup φ U (β q.1)) q.2.out.val) := by
    let a := integralOrbitRepresentative (betaSubgroup φ U (β q.1)) f
      (fun x=>P (β q.1 • j x)) q.2
    have ha : P ((β q.1*φ a) • j f) := by
      rw [mul_smul,←hj]
      rw [integralOrbitRepresentative_spec]
      exact q.2.out.property.2
    let c := betaAdmissibleCoset φ U f j P hj β q
    have hq : E q=Quotient.mk _ c := betaIntegralOrbitEquiv_spec φ U f j P hP hj β cover unique q
    have he : orbitRel H J (E q).out c :=
      Quotient.exact ((Quotient.out_eq _).trans hq)
    have hc := Nat.card_congr ((stabilizerEquivStabilizerOfOrbitRel he).toEquiv.trans
      (admissibleCosetStabilizerEquiv φ U f j P hj (β q.1) a ha))
    rw [show a • f=q.2.out.val from integralOrbitRepresentative_spec _ _ _ _] at hc
    exact hc
  simp_rw [←hcard]
  have hs := Fintype.sum_equiv E (fun q=>(1:ℝ)/Nat.card (stabilizer H (E q).out))
    (fun q=>(1:ℝ)/Nat.card (stabilizer H q.out)) (fun _=>rfl)
  rw [hs]
  have h := finiteOrbit_stabilizer_mass H J
  rw [←Nat.card_congr MulOpposite.opEquiv] at h
  exact h

include hP hj cover unique in
theorem betaIntegralOrbit_normalized_mass [Finite (stabilizer G f)] [Finite (AdmissibleCoset U f j P)]
    [Nonempty (AdmissibleCoset U f j P)] :
    ∃ hfin : Finite (BetaIntegralOrbits φ U f j P β),
      letI : Finite (BetaIntegralOrbits φ U f j P β) := hfin
      letI : Fintype (BetaIntegralOrbits φ U f j P β) := Fintype.ofFinite _
      (1:ℝ)/Nat.card (AdmissibleCoset U f j P) *
        (∑ q : BetaIntegralOrbits φ U f j P β,
          (1:ℝ)/Nat.card (stabilizer (betaSubgroup φ U (β q.1)) q.2.out.val)) =
        1/Nat.card (stabilizer G f) := by
  obtain ⟨hfin,h⟩ := betaIntegralOrbit_mass φ U f j P hP hj β cover unique
  refine ⟨hfin,?_⟩
  let := hfin
  let : Fintype (BetaIntegralOrbits φ U f j P β) := Fintype.ofFinite _
  rw [h]
  have hJ : (Nat.card (AdmissibleCoset U f j P):ℝ)≠0 := by
    exact_mod_cast (Nat.card_pos (α:=AdmissibleCoset U f j P)).ne'
  field_simp

include hP hj cover unique in
theorem betaIntegralOrbit_normalized_mass_of_card [Finite (stabilizer G f)] [Finite (AdmissibleCoset U f j P)]
    [Nonempty (AdmissibleCoset U f j P)] (N : ℕ) (hN : Nat.card (stabilizer G f)=N) :
    ∃ hfin : Finite (BetaIntegralOrbits φ U f j P β),
      letI : Finite (BetaIntegralOrbits φ U f j P β) := hfin
      letI : Fintype (BetaIntegralOrbits φ U f j P β) := Fintype.ofFinite _
      (1:ℝ)/Nat.card (AdmissibleCoset U f j P) *
        (∑ q : BetaIntegralOrbits φ U f j P β,
          (1:ℝ)/Nat.card (stabilizer (betaSubgroup φ U (β q.1)) q.2.out.val)) = 1/N := by
  rw [←hN]
  exact betaIntegralOrbit_normalized_mass φ U f j P hP hj β cover unique

end SelmerRank
