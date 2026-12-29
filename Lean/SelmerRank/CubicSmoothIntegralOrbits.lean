import SelmerRank.CubicActualLocalLift
import SelmerRank.CubicSmoothChart
import SelmerRank.SmoothOrbitCounting

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open NumberField Matrix MvPolynomial
open scoped Classical NumberField

namespace SelmerRank

/-- A chart step lies in the integral determinant-one orbit, since all
the chart matrices are products of elementary determinant-one matrices. -/
def cubicChartStep {R : Type} [CommRing R] (a b : Fin 10→R) : Prop :=
  ∃ t : Fin 8→R, (fun i=>eval t (cubicSLChart a i))=b

variable {K : Type} [Field K] [NumberField K]

/-- There is a uniform bound for any finite family of distinct integral
chart-equivalence classes of smooth residue arrivals with fixed actual
invariants. The full SL(3) orbit relation contains chart equivalence. -/
theorem cubic_smoothIntegralOrbit_count (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀) :
    ∃ C N : ℕ,∀ (v : FinitePrime K),
      (2:LocalResidue v)≠0 → (3:LocalResidue v)≠0 → (1296:LocalResidue v)≠0 → (46656:LocalResidue v)≠0 →
      N<Nat.card (LocalResidue v) →
      ∀ {O : Type} [Fintype O] (a : O→Fin 10→LocalIntegers v) (A B : LocalIntegers v),
      (∀ o,ternaryCubicExplicitInvariantPair.evalA (a o)=A ∧
        ternaryCubicExplicitInvariantPair.evalB (a o)=B) →
      (∀ o,ternaryCubicDeltaStarData.eval (IsLocalRing.residue (LocalIntegers v) ∘ a o)=0 ∧
        ¬ternaryCubicDeltaStarData.singular (IsLocalRing.residue (LocalIntegers v) ∘ a o)) →
      (∀ o o',o≠o'→¬Relation.EqvGen cubicChartStep (a o) (a o')) →
      Fintype.card O≤C := by
  let T := MvPolynomial (Fin 10) ℤ
  let P (_ : Unit) (i : Fin 10) : MvPolynomial (Fin 8) T := cubicSLChart X i
  let I := ternaryCubicExplicitInvariantPair
  obtain ⟨C,D,hC⟩ := smoothOrbitCounting_bound I.A I.B P
  obtain ⟨N₁,hN₁⟩ := cubic_smoothArrival_minor v₀ hInv
  obtain ⟨N₂,hN₂⟩ := cubic_actualLocal_lift v₀ hInv
  refine ⟨C,max (2*D) (max N₁ N₂),?_⟩
  intro v h₂ h₃ hA hB hq O _ a A B hI hs hdisj
  let k := LocalResidue v
  let φ := IsLocalRing.residue (LocalIntegers v)
  let : Fintype k := Fintype.ofFinite _
  let x (o : O) : Fin 10→k := φ ∘ a o
  let ψ (o : O) : T→+*k := eval₂Hom (Int.castRingHom k) (x o)
  have hq₂ : N₂<Nat.card k := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  rw [Nat.card_eq_fintype_card] at hq
  have hq₁ : N₁<Fintype.card k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hmap (o : O) (i : Fin 10) : map (ψ o) (P () i)=cubicSLChart (x o) i := by
    dsimp [P]
    rw [cubicSLChart_coeff_map]
    congr 1
    funext j
    exact eval₂_X (Int.castRingHom k) (x o) j
  have hj (o : O) : ∃ J : Fin 8→Fin 10,((cubicTangentMatrix (x o)).submatrix J id).det≠0 := by
    obtain ⟨i,j,_,J,_,_,hm,_⟩ := hN₁ h₂ h₃ hA hB hq₁ (x o) (hs o).1 (hs o).2
    exact ⟨J,hm⟩
  choose J hJ using hj
  refine hC (Int.castRingHom k) (φ A) (φ B) (fun _ : O=>()) ψ J (fun _=>0)
    (lt_of_le_of_lt (le_max_left _ _) hq) ?_ ?_ ?_
  · intro o
    simp_rw [hmap]
    exact hJ o
  · intro o t
    simp_rw [hmap]
    let b := fun i=>eval t (cubicSLChart (x o) i)
    have hv := cubicSLChart_invariant v₀ hInv (x o) t
    have hreg := cubicSLChart_smooth v₀ hInv (x o) t (hs o).1 (hs o).2
    have h₁ : I.evalA (x o)=φ A := by
      change I.evalA (fun i=>φ (a o i))=φ A
      rw [←I.evalA_map, (hI o).1]
    have hvB : I.evalB (x o)=φ B := by
      change I.evalB (fun i=>φ (a o i))=φ B
      rw [←I.evalB_map, (hI o).2]
    change I.evalA b=φ A ∧ I.evalB b=φ B ∧ _
    refine ⟨hv.1.trans h₁,hv.2.trans hvB,?_⟩
    obtain ⟨i,j,_,_,_,_,_,hm⟩ := hN₁ h₂ h₃ hA hB hq₁ b hreg.1 hreg.2
    exact ⟨i,j,hm⟩
  · intro o o' hne t t' he
    apply hdisj o o' hne
    simp_rw [hmap] at he
    choose u hu₀ using fun i=>IsLocalRing.residue_surjective (R:=LocalIntegers v) (t i)
    choose u' hu₀' using fun i=>IsLocalRing.residue_surjective (R:=LocalIntegers v) (t' i)
    let b := fun i=>eval u (cubicSLChart (a o) i)
    let b' := fun i=>eval u' (cubicSLChart (a o') i)
    have hb : φ ∘ b=fun i=>eval t (cubicSLChart (x o) i) := by
      funext i
      change φ (eval u (cubicSLChart (a o) i))=_
      rw [MvPolynomial.map_eval,cubicSLChart_coeff_map,show φ ∘ u=t from funext hu₀]
      rfl
    have hb' : φ ∘ b'=fun i=>eval t' (cubicSLChart (x o') i) := by
      funext i
      change φ (eval u' (cubicSLChart (a o') i))=_
      rw [MvPolynomial.map_eval,cubicSLChart_coeff_map,show φ ∘ u'=t' from funext hu₀']
      rfl
    have hsame : φ ∘ b=φ ∘ b' := hb.trans (he.trans hb'.symm)
    have hval := cubicSLChart_invariant v₀ hInv (a o) u
    have hval' := cubicSLChart_invariant v₀ hInv (a o') u'
    have hreg := cubicSLChart_smooth v₀ hInv (x o') t' (hs o').1 (hs o').2
    have hreg' : ternaryCubicDeltaStarData.eval (φ ∘ b')=0 ∧
        ¬ternaryCubicDeltaStarData.singular (φ ∘ b') := by rw [hb']; exact hreg
    obtain ⟨w,_,hw⟩ := hN₂ v h₂ h₃ hA hB hq₂ b b'
      (fun i=>congrFun hsame i)
      (hval.1.trans ((hI o).1.trans ((hI o').1.symm.trans hval'.1.symm)))
      (hval.2.trans ((hI o).2.trans ((hI o').2.symm.trans hval'.2.symm))) hreg'.1 hreg'.2
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨u,rfl⟩)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨w,funext hw⟩)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨u',rfl⟩)))

end SelmerRank
