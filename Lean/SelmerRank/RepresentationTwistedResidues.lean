import SelmerRank.RepresentationTwistedCRT
import SelmerRank.LocalVectorResidueMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

abbrev TwistedResidueTuple (S : Finset (FinitePrime K)) (n : S→ℕ) (r : ℕ) :=
  ∀ v : S,Fin r→LocalIntegers v.val ⧸ localResidueIdeal v.val (n v)

def twistedResidue (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (S : Finset (FinitePrime K)) (n : S→ℕ) (z : TwistedAdelicVectors β) :
    TwistedResidueTuple S n r :=
  fun v=>localVectorResidue v.val r (n v) ((twistedVectorEquiv β).symm z v.val)

def twistedGlobalResidue (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (S : Finset (FinitePrime K)) (n : S→ℕ) (x : GlobalTwistedVectors β) :
    TwistedResidueTuple S n r :=
  twistedResidue β S n (twistedDiagonal β x)

/-- Every finite transformed residue tuple is represented by a global
vector integral in all the actual twisted local lattices. -/
theorem twistedGlobalResidue_surjective (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (T : Finset (FinitePrime K)) (hβ : ∀ v∉T,∀ x : Fin r→LocalField v,β v x=x)
    (S : Finset (FinitePrime K)) (n : S→ℕ) :
    Function.Surjective (twistedGlobalResidue β S n) := by
  intro a
  choose y hy using fun v : S=>localVectorResidue_surjective v.val r (n v) (a v)
  let b : AdelicVectors K r := fun v=>if hv : v∈S then y ⟨v,hv⟩ else 0
  let z := twistedVectorEquiv β b
  obtain ⟨x,hx⟩ := twistedDiagonal_approx β T hβ S n z
  refine ⟨x,?_⟩
  funext v i
  have hy' : Ideal.Quotient.mk (localResidueIdeal v.val (n v)) (b v.val i)=a v i := by
    change localVectorResidue v.val r (n v) (b v.val) i=_
    have hb : b v.val=y v := by simp [b,v.property]
    rw [hb,hy]
  rw [←hy']
  apply Ideal.Quotient.eq.mpr
  rw [mem_localResidueIdeal]
  have hz : β v.val (z v.val).val i=(b v.val i:LocalField v.val) :=
    congrFun (ContinuousLinearEquiv.apply_symm_apply (β v.val)
      (fun j=>(b v.val j:LocalField v.val))) i
  have he := hx v i
  rw [hz] at he
  exact he

/-- The quotient by the actual transformed residue relation is exactly
the product of local coordinate residue spaces. -/
def twistedGlobalResidueEquiv (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (T : Finset (FinitePrime K)) (hβ : ∀ v∉T,∀ x : Fin r→LocalField v,β v x=x)
    (S : Finset (FinitePrime K)) (n : S→ℕ) :
    Quotient (Setoid.ker (twistedGlobalResidue β S n)) ≃ TwistedResidueTuple S n r :=
  Equiv.ofBijective (Quotient.lift (twistedGlobalResidue β S n) (fun _ _ he=>he))
    ⟨fun a b=>Quotient.inductionOn₂ a b (fun _ _ he=>Quotient.sound he),
      fun a=>let ⟨x,hx⟩ := Classical.indefiniteDescription _ (twistedGlobalResidue_surjective β T hβ S n a)
             ⟨Quotient.mk _ x,hx⟩⟩

/-- Each actual twisted residue cylinder has precisely the product
probability of its local residue classes. -/
theorem twistedResidue_fiber_mass (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (S : Finset (FinitePrime K)) (n : S→ℕ) (a : TwistedResidueTuple S n r) :
    twistedVectorLaw β (twistedResidue β S n ⁻¹' {a})=
      ∏ v : S,ENNReal.ofReal (1/primeNorm v.val^(n v*r)) := by
  let E (v : FinitePrime K) : Set (Fin r→LocalIntegers v) :=
    if hv : v∈S then localVectorResidue v r (n ⟨v,hv⟩) ⁻¹' {a ⟨v,hv⟩} else univ
  have hE (v : FinitePrime K) (hv : v∈S) : MeasurableSet (E v) := by
    simp only [E,hv,dite_eq_left]
    exact localVectorResidue_fiber_measurable v r (n ⟨v,hv⟩) (a ⟨v,hv⟩)
  have hset : twistedResidue β S n ⁻¹' {a} =
      (twistedVectorEquiv β).symm ⁻¹' ((↑S : Set (FinitePrime K)).pi E) := by
    ext z
    change twistedResidue β S n z=a ↔ ∀ v∈S,(twistedVectorEquiv β).symm z v∈E v
    rw [funext_iff]
    constructor
    · intro hz v hv
      simpa only [twistedResidue,E,hv,dite_eq_left,mem_preimage,mem_singleton_iff] using hz ⟨v,hv⟩
    · intro hz v
      simpa only [twistedResidue,E,v.property,dite_eq_left,mem_preimage,mem_singleton_iff] using hz v.val v.property
  have hm : MeasurableSet (twistedResidue β S n ⁻¹' {a}) := by
    rw [hset]
    exact (MeasurableSet.pi S.countable_toSet hE).preimage (twistedVectorEquiv β).symm.measurable
  rw [twistedVectorLaw,Measure.map_apply (twistedVectorEquiv β).measurable hm,hset]
  have he : (twistedVectorEquiv β) ⁻¹'
      ((twistedVectorEquiv β).symm ⁻¹' ((↑S : Set (FinitePrime K)).pi E))=
      (↑S : Set (FinitePrime K)).pi E := by
    ext z
    simp
  rw [he,vectorLaw,Measure.infinitePi_pi _ hE,←Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro v _
  have hme := localVectorResidue_fiber_mass v.val r (n v) (a v)
  rw [show E v.val=localVectorResidue v.val r (n v) ⁻¹' {a v} by simp [E,v.property]]
  rw [←hme,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end SelmerRank.HomogeneousDiscriminant
