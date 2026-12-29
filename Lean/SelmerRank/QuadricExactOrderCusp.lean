import SelmerRank.QuadricResolventTorsor
import SelmerRank.QuadricHomogeneousData
import SelmerRank.CuspData

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K] [CharZero K]

def quadricModelCoeff (a : Fin 20→K) (i : ℕ) : K :=
  if h : i<20 then a ⟨i,h⟩ else 0

omit [Field K] [CharZero K] in
theorem quadricCoordinates_symmetric (a : Fin 20→K) :
    (quadricCoordinates a).1.transpose=(quadricCoordinates a).1 ∧
      (quadricCoordinates a).2.transpose=(quadricCoordinates a).2 := by
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem quadric_exactOrder_downset_avoids (a : Fin 20→K) (hdisc : quadricDiscriminant a≠0)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 4) (hc : 2 • cocycleClass c≠0)
    (e : GeometricTorsion W 2 ≃ ((quadricResolventQuartic (quadricCoordinates a).1
      (quadricCoordinates a).2).map (algebraMap K (AlgebraicClosure K))).projectiveRoots)
    (he : ∀ σ P,(e (cocycleAction (cocycleTwoOfFour c) σ P)).val=projectiveLineGaloisMap σ (e P).val)
    (U : Finset ℕ) (hzero : ∀ i∈U,quadricModelCoeff a i=0) :
    ∀ b∈cuspData4.forbidden,¬b⊆U := by
  let Q := (quadricCoordinates a).1
  let P := (quadricCoordinates a).2
  have hQs : Q.transpose=Q := (quadricCoordinates_symmetric a).1
  have hPs : P.transpose=P := (quadricCoordinates_symmetric a).2
  intro b hb hsub
  simp only [cuspData4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · have h0 : a 0=0 := hzero 0 (hsub (by decide))
    have h1 : a 1=0 := hzero 1 (hsub (by decide))
    have h2 : a 2=0 := hzero 2 (hsub (by decide))
    have h3 : a 3=0 := hzero 3 (hsub (by decide))
    have hrow : ∀ j,Q 0 j=0 := by
      intro j
      fin_cases j <;> simp [Q,quadricCoordinates,h0,h1,h2,h3]
    exact hc (quadricResolvent_root_double_class_zero c _ (quadricForbidden_row Q P hrow) e he)
  · have h0 : a 0=0 := hzero 0 (hsub (by decide))
    have h1 : a 1=0 := hzero 1 (hsub (by decide))
    have h2 : a 2=0 := hzero 2 (hsub (by decide))
    have h4 : a 4=0 := hzero 4 (hsub (by decide))
    have h5 : a 5=0 := hzero 5 (hsub (by decide))
    have hrow : ∀ i j : Fin 4,i.val<2→j.val<3→Q i j=0 := by
      intro i j hi hj
      have hi' : i=0 ∨ i=1 := by omega
      have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl|rfl <;> simp [Q,quadricCoordinates,h0,h1,h2,h4,h5]
    exact hc (quadricResolvent_root_double_class_zero c _ (quadricForbidden_twoRows Q P hrow) e he)
  · have h0 : a 0=0 := hzero 0 (hsub (by decide))
    have h1 : a 1=0 := hzero 1 (hsub (by decide))
    have h2 : a 2=0 := hzero 2 (hsub (by decide))
    have h10 : a 10=0 := hzero 10 (hsub (by decide))
    have h11 : a 11=0 := hzero 11 (hsub (by decide))
    have h12 : a 12=0 := hzero 12 (hsub (by decide))
    have hQ : ∀ j : Fin 4,j.val<3→Q 0 j=0 := by
      intro j hj
      have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases hj' with rfl|rfl|rfl <;> simp [Q,quadricCoordinates,h0,h1,h2]
    have hP : ∀ j : Fin 4,j.val<3→P 0 j=0 := by
      intro j hj
      have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases hj' with rfl|rfl|rfl <;> simp [P,quadricCoordinates,h10,h11,h12]
    exact hdisc (quadricForbidden_firstRowPair Q P hQ hP hQs hPs)
  · have h0 : a 0=0 := hzero 0 (hsub (by decide))
    have h1 : a 1=0 := hzero 1 (hsub (by decide))
    have h4 : a 4=0 := hzero 4 (hsub (by decide))
    have h10 : a 10=0 := hzero 10 (hsub (by decide))
    have h11 : a 11=0 := hzero 11 (hsub (by decide))
    have h14 : a 14=0 := hzero 14 (hsub (by decide))
    have hQ : ∀ i j : Fin 4,i.val<2→j.val<2→Q i j=0 := by
      intro i j hi hj
      have hi' : i=0 ∨ i=1 := by omega
      have hj' : j=0 ∨ j=1 := by omega
      rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl <;> simp [Q,quadricCoordinates,h0,h1,h4]
    have hP : ∀ i j : Fin 4,i.val<2→j.val<2→P i j=0 := by
      intro i j hi hj
      have hi' : i=0 ∨ i=1 := by omega
      have hj' : j=0 ∨ j=1 := by omega
      rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl <;> simp [P,quadricCoordinates,h10,h11,h14]
    exact hdisc (quadricForbidden_corner Q P hQ hP hQs hPs)

theorem quadric_exactOrder_downset_covered (a : Fin 20→K) (hdisc : quadricDiscriminant a≠0)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 4) (hc : 2 • cocycleClass c≠0)
    (e : GeometricTorsion W 2 ≃ ((quadricResolventQuartic (quadricCoordinates a).1
      (quadricCoordinates a).2).map (algebraMap K (AlgebraicClosure K))).projectiveRoots)
    (he : ∀ σ P,(e (cocycleAction (cocycleTwoOfFour c) σ P)).val=projectiveLineGaloisMap σ (e P).val)
    (U : Finset ℕ) (hd : cuspData4.DownClosed U) (hzero : ∀ i∈U,quadricModelCoeff a i=0) :
    ∃ s∈cuspData4.maxima,U⊆s :=
  cuspCover4 U hd (quadric_exactOrder_downset_avoids a hdisc W c hc e he U hzero)

end SelmerRank
