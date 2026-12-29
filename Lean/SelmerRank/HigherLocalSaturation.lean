import SelmerRank.HigherLocalBound
import SelmerRank.HigherLocalIntegral
import SelmerRank.HigherLocalPrecision

/-! In the upper bound the local saturation only needs the orbits
with integral representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set Matrix
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherLocalComparison
open WeilPairAction HigherWeilNormalized HigherWeilOrbitAtlas HigherWeilIntegralWeight
open HigherWeilDisintegration HigherWeilLocalFactor HigherLocalIntegral HigherLocalModels
variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    (v : FinitePrime K)
local instance atFinite : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

def saturated (C : Chart (LocalField v) N G m n k d) (p : (Fin d → (LocalField v)) → (Fin 2 → (LocalField v)))
    (sol : (Fin d → (LocalField v)) → Prop) (b : ℕ) : Set (Fin d → (LocalField v)) :=
  {x | p x ∈ quarticLocalInvariantBase v b ∧ sol x ∧ ∃ g : G, localVectorIntegral v (C.act g x)}

variable (C : Chart (LocalField v) N G m n k d)
    (p : (Fin d → (LocalField v)) → (Fin 2 → (LocalField v)))
    (sol : (Fin d → (LocalField v)) → Prop) (b : ℕ)

theorem saturated_invariant
    (hp : ∀ g x, p (C.act g x) = p x)
    (hsol : ∀ g x, sol x → sol (C.act g x)) :
    ∀ g x, x ∈ saturated v C p sol b → C.act g x ∈ saturated v C p sol b := by
  rintro g x ⟨hx,hy,a,ha⟩
  refine ⟨by rw [hp]; exact hx,hsol g x hy,a*g⁻¹,?_⟩
  rw [← C.act_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact ha

theorem saturated_change (hp : ∀ g x, p (C.act g x) = p x)
    (x : Fin d → (LocalField v)) (hx : x ∈ saturated v C p sol b) :
    SameDisc v C p x := by
  obtain ⟨g,hg⟩ := hx.2.2
  let a := C.inverseLift g
  have ha : (C.span a).det ≠ 0 := left_ne_zero_of_mul ((C.character a).trans_ne one_ne_zero)
  have ha' : (C.quad a).det ≠ 0 := by
    have h : (C.quad a).det * (C.quad a⁻¹).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
    exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  exact ⟨_,_,ha,ha',hg,congrArg (fun z => (quarticLocalShortCurve v z).Δ) (hp g x)⟩

theorem saturated_open (hp : ∀ g x, p (C.act g x) = p x)
    (hsol : ∀ g x, sol x → sol (C.act g x))
    (hact : ∀ g, Continuous (C.act g))
    (hu : IsOpen {x | p x ∈ quarticLocalInvariantBase v b ∧ sol x ∧ localVectorIntegral v x}) :
    IsOpen (saturated v C p sol b) := by
  have h : saturated v C p sol b =
      ⋃ g, C.act g ⁻¹' {x | p x ∈ quarticLocalInvariantBase v b ∧ sol x ∧ localVectorIntegral v x} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx,hy,g,hg⟩
      exact ⟨g,by rw [mem_preimage,mem_ofPred_eq,hp]; exact ⟨hx,hsol _ _ hy,hg⟩⟩
    · rintro ⟨g,hx,hy,hg⟩
      rw [hp] at hx
      have hz := hsol g⁻¹ _ hy
      rw [← C.act_mul,inv_mul_cancel,C.act_one] at hz
      exact ⟨hx,hz,g,hg⟩
  rw [h]
  exact isOpen_iUnion fun g => hu.preimage (hact g)

theorem saturated_member (x : Fin d → (LocalField v)) (hx : localVectorIntegral v x) :
    x ∈ saturated v C p sol b ↔ p x ∈ quarticLocalInvariantBase v b ∧ sol x :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,1,by rw [C.act_one]; exact hx⟩⟩


def castIntegral (d : ℕ) (x : Fin d → LocalIntegers v) : Fin d → (LocalField v) := (LocalIntegers v).subtype ∘ x

theorem cast_open (d : ℕ) : Topology.IsOpenEmbedding (castIntegral v d) :=
  Topology.IsOpenEmbedding.piMap (fun _ : Fin d => (localRing_isOpen v).isOpenEmbedding_subtypeVal)

theorem integral_open {i e : ℕ} (D : HomogeneousDiscriminant i e)
    (p : (Fin (i+1) → (LocalField v)) → Fin 2 → (LocalField v)) (hp : Continuous p)
    (sol : ∀ v : FinitePrime K, (Fin (i+1) → LocalField v) → Prop)
    (hsol : HigherRecord.SolublePrecision (D:=D) sol 4)
    (hdisc : ∀ x : Fin (i+1) → LocalIntegers v, regular (p (castIntegral v _ x)) → D.eval x ≠ 0)
    (b : ℕ) :
    IsOpen {x | p x ∈ quarticLocalInvariantBase v b ∧ sol v x ∧ localVectorIntegral v x} := by
  let I := castIntegral v (i+1)
  let U := {x | p (I x) ∈ quarticLocalInvariantBase v b ∧ sol v (I x)}
  have hU : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨hx,hx'⟩
    let j := 4 * (1 + localNatOrder v (D.eval x))
    let A := localVectorResidue v (i+1) j ⁻¹' {localVectorResidue v (i+1) j x}
    let B := (p ∘ I) ⁻¹' quarticLocalInvariantBase v b
    refine ⟨A ∩ B,fun y hy => ⟨hy.2,?_⟩,
      (localVectorResidue_fiber_open v _ _ _).inter
        ((quarticLocalInvariantBase_isOpen v b).preimage (hp.comp (cast_open v _).continuous)),rfl,hx⟩
    have he : localVectorCongruent v x y j :=
      fun t => Ideal.Quotient.eq.mp (congrFun (show localVectorResidue v _ _ y = _ from hy.1).symm t)
    exact (hsol v x y (hdisc x (integral_base v b _ hx).1) he).mp hx'
  have he : {x | p x ∈ quarticLocalInvariantBase v b ∧ sol v x ∧ localVectorIntegral v x} = I '' U := by
    ext x
    constructor
    · rintro ⟨hx,hs,hi⟩
      exact ⟨fun i => ⟨x i,hi i⟩,⟨hx,hs⟩,rfl⟩
    · rintro ⟨y,⟨hy,hs⟩,rfl⟩
      exact ⟨hy,hs,fun i => (y i).property⟩
  rw [he]
  exact (cast_open v _).isOpenMap _ hU

end SelmerRank.HigherLocalComparison
