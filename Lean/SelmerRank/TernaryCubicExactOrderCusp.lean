import SelmerRank.TernaryCubicFlexTorsor
import SelmerRank.CuspData

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K] [CharZero K]

def ternaryCubicModelCoeff (a : Fin 10→K) (i : ℕ) : K :=
  if h : i<10 then a ⟨i,h⟩ else 0

theorem cubic_exactOrder_downset_avoids (a : Fin 10→K) (hdisc : ternaryCubicDiscriminant a≠0)
    (D : CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)
    (hD : ∀ p∈D.support,p∈projectiveImage (F:=AlgebraicClosure K)
      {t | cubicCurvePoint (fun i=>algebraMap K (AlgebraicClosure K) (a i)) t ∧ t 2=0})
    (hdeg : D.sum (fun _ n=>n)=3)
    {C : Type} (classOf : (CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)→C)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 3) (hc : cocycleClass c≠0)
    (e : GeometricTorsion W 3 ≃ CubicFlexSet a classOf D)
    (he : ∀ σ P,(e (cocycleAction c σ P)).val=cubicGaloisProjectiveMap σ (e P).val)
    (U : Finset ℕ) (hzero : ∀ i∈U,ternaryCubicModelCoeff a i=0) :
    ∀ b∈cuspData3.forbidden,¬b⊆U := by
  intro b hb hsub
  simp only [cuspData3,List.mem_cons,List.not_mem_nil,or_false] at hb
  have hz (i : ℕ) (hi : i∈b) : ternaryCubicModelCoeff a i=0 := hzero i (hsub hi)
  rcases hb with rfl|rfl
  · apply hdisc
    exact ternaryCubicDiscriminant_zero_first a
      (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide))
  · apply hc
    exact cubicFlexPattern_cocycle_zero a (hz 0 (by decide)) (hz 1 (by decide))
      (hz 3 (by decide)) hdisc D hD hdeg classOf W c e he

theorem cubic_exactOrder_downset_covered (a : Fin 10→K) (hdisc : ternaryCubicDiscriminant a≠0)
    (D : CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)
    (hD : ∀ p∈D.support,p∈projectiveImage (F:=AlgebraicClosure K)
      {t | cubicCurvePoint (fun i=>algebraMap K (AlgebraicClosure K) (a i)) t ∧ t 2=0})
    (hdeg : D.sum (fun _ n=>n)=3)
    {C : Type} (classOf : (CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)→C)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 3) (hc : cocycleClass c≠0)
    (e : GeometricTorsion W 3 ≃ CubicFlexSet a classOf D)
    (he : ∀ σ P,(e (cocycleAction c σ P)).val=cubicGaloisProjectiveMap σ (e P).val)
    (U : Finset ℕ) (hd : cuspData3.DownClosed U) (hzero : ∀ i∈U,ternaryCubicModelCoeff a i=0) :
    ∃ s∈cuspData3.maxima,U⊆s :=
  cuspCover3 U hd (cubic_exactOrder_downset_avoids a hdisc D hD hdeg classOf W c hc e he U hzero)

end SelmerRank
