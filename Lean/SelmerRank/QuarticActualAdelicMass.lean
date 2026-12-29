import SelmerRank.QuarticAdmissibleProduct
import SelmerRank.QuarticAdelicMass
import Mathlib.GroupTheory.DoubleCoset

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticAdelicClass (K : Type) [Field K] [NumberField K] :=
  DoubleCoset.Quotient (quarticAdelicU (K:=K) : Set (QuarticFiniteAdeles K))
    (quarticAdelicDiagonal (K:=K)).range

def quarticAdelicBeta (q : QuarticAdelicClass K) : QuarticFiniteAdeles K := q.out

theorem quarticAdelicBeta_cover (l : QuarticFiniteAdeles K) :
    ∃ i : QuarticAdelicClass K,∃ u : quarticAdelicU (K:=K),∃ g : (PGL(Fin 2,K))ᵐᵒᵖ,
      l=(u:QuarticFiniteAdeles K)*quarticAdelicBeta i*quarticAdelicDiagonal g := by
  let i := DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range l
  have h : DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range
      (quarticAdelicBeta i)=DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range l :=
    DoubleCoset.out_eq' i
  obtain ⟨u,hu,k,hk,he⟩ := DoubleCoset.eq.mp h
  obtain ⟨g,rfl⟩ := hk
  exact ⟨i,⟨u,hu⟩,g,he⟩

theorem quarticAdelicBeta_unique (i i' : QuarticAdelicClass K)
    (h : ∃ u : quarticAdelicU (K:=K),∃ g : (PGL(Fin 2,K))ᵐᵒᵖ,
      quarticAdelicBeta i'=(u:QuarticFiniteAdeles K)*quarticAdelicBeta i*quarticAdelicDiagonal g) :
    i=i' := by
  obtain ⟨u,g,h⟩ := h
  have he : DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range
      (quarticAdelicBeta i)=DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range
        (quarticAdelicBeta i') :=
    DoubleCoset.eq.mpr ⟨u.val,u.property,quarticAdelicDiagonal g,⟨g,rfl⟩,h⟩
  exact (DoubleCoset.out_eq' i).symm.trans (he.trans (DoubleCoset.out_eq' i'))

namespace QuarticDescent

theorem actual_admissible_finite_card (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (hp : ∀ v,0≤contentOrder v p) :
    Finite (QuarticAdelicAdmissible f.val) ∧ Nonempty (QuarticAdelicAdmissible f.val) ∧
      Nat.card (QuarticAdelicAdmissible f.val)=
        ∏ᶠ v : FinitePrime K,Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f.val v)) := by
  have hgood := quarticAdelicLocal_good f.val f.property.2.2
  let S := (eventually_cofinite.mp hgood).toFinset
  have hS : ∀ v∉S,(quarticAdelicModel f.val v).IsLocalIntegral v ∧
      Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f.val v))=1 := by
    intro v hv
    by_contra h
    exact hv ((eventually_cofinite.mp hgood).mem_toFinset.mpr h)
  have hloc (v : FinitePrime K) := local_admissible_finite_nonempty p f hs v (hp v)
  obtain ⟨hfin,hcard⟩ := quarticAdelicAdmissible_card f.val S hS (fun v=>(hloc v).1)
  let e := quarticAdelicAdmissibleEquiv f.val S hS
  let q := fun v : S=>Classical.choice (hloc v.val).2
  exact ⟨hfin,⟨e.symm q⟩,hcard⟩

/-- The local factors are the full admissible coset counts. -/
def quarticAdelicLocalWeight (f : BinaryQuartic K) : ℝ :=
  ∏ᶠ v : FinitePrime K,(1:ℝ)/Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f v))

theorem quarticAdelicLocalWeight_eq (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (hp : ∀ v,0≤contentOrder v p) :
    quarticAdelicLocalWeight f.val=(1:ℝ)/Nat.card (QuarticAdelicAdmissible f.val) := by
  unfold quarticAdelicLocalWeight
  rw [(actual_admissible_finite_card p f hs hp).2.2,Nat.cast_finprod']
  simp only [one_div,finprod_inv_distrib]

abbrev QuarticActualIntegralOrbits (f : BinaryQuartic K) :=
  BetaIntegralOrbits (quarticAdelicDiagonal (K:=K)) quarticAdelicU f quarticAdelicModel
    quarticAdelicIntegral quarticAdelicBeta

/-- Arithmetic integral-orbit weight of one soluble rational orbit. -/
def quarticActualOrbitMass (f : BinaryQuartic K) : ℝ :=
  quarticAdelicLocalWeight f *
    (∑ᶠ q : QuarticActualIntegralOrbits f,
      (1:ℝ)/Nat.card (stabilizer (betaSubgroup (quarticAdelicDiagonal (K:=K)) quarticAdelicU
        (quarticAdelicBeta q.1)) q.2.out.val))

theorem quarticActualOrbitMass_eq (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (hp : ∀ v,0≤contentOrder v p) :
    Finite (QuarticActualIntegralOrbits f.val) ∧
      quarticActualOrbitMass f.val=1/(Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0}:ℝ) := by
  obtain ⟨hfin,hne,_⟩ := actual_admissible_finite_card p f hs hp
  let : Finite (QuarticAdelicAdmissible f.val) := hfin
  let : Nonempty (QuarticAdelicAdmissible f.val) := hne
  have hm := quartic_adelicMass p f (quarticAdelicDiagonal (K:=K)) quarticAdelicU quarticAdelicModel
    quarticAdelicIntegral quarticAdelicIntegral_smul_iff quarticAdelicModel_smul quarticAdelicBeta
      quarticAdelicBeta_cover quarticAdelicBeta_unique
  obtain ⟨hfo,he⟩ := hm
  refine ⟨hfo,?_⟩
  let : Finite (QuarticActualIntegralOrbits f.val) := hfo
  let : Fintype (QuarticActualIntegralOrbits f.val) := Fintype.ofFinite _
  rw [quarticActualOrbitMass,quarticAdelicLocalWeight_eq p f hs hp,finsum_eq_sum_of_fintype]
  exact he

end QuarticDescent
end SelmerRank
