import SelmerRank.HigherWeilJet
import SelmerRank.InvariantDualDerivative
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Strict derivative of a group chart followed by a two-variable section.
Coordinates are reordered in the image using the same equivalence as in
the determinant calculation. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3600
noncomputable section
open Matrix TrivSqZeroExt
open scoped Classical

namespace SelmerRank.HigherWeilDerivative
open HigherWeilJet

abbrev Axis (m : ℕ) := Fin m ⊕ Fin 2

structure Formula (m n : ℕ) where
  index : Axis m ≃ Fin n
  den : {R : Type} → [CommRing R] → (Fin m → R) → R
  act : {R : Type} → [CommRing R] → R → (Fin m → R) → (Fin n → R) → (Fin n → R)
  tangent : {F : Type} → [Field F] → (Fin n → F) → Matrix (Fin n) (Fin m) F
  den_map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : Fin m → R),
    f (den t) = den (f ∘ t)
  act_map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : R)
    (t : Fin m → R) (a : Fin n → R), f ∘ act s t a = act (f s) (f ∘ t) (f ∘ a)
  den_zero : ∀ {R : Type} [CommRing R], den (0:Fin m → R) = 1
  act_dual : ∀ {F : Type} [Field F] (t : Fin m → F) (a b : Fin n → F) (i : Fin n),
    let d := fun j => (inr (t j) : TrivSqZeroExt F F)
    (act (1 - inr (den d).snd) d (dualVector a b) i).snd = (tangent a *ᵥ t + b) i

variable {m n : ℕ} {F : Type} [NontriviallyNormedField F]

def base (m : ℕ) (z : Fin 2 → F) : Axis m → F := Sum.elim 0 z

def params : (Axis m → F) →L[F] (Fin 2 → F) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)

def sectionJet (σ : (Fin 2 → F) → Fin n → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin n → F)) (hL : HasStrictFDerivAt σ L z)
    (i : Fin n) : RingAt F (base m z) :=
  ⟨(fun y => σ (params y) i, fun u => ⟨σ z i,L (params u) i⟩),
    fun _ => rfl,((ContinuousLinearMap.proj i).comp L).comp params,
    ((ContinuousLinearMap.proj i).hasStrictFDerivAt.comp z hL).comp (base m z) params.hasStrictFDerivAt,
    fun _ => rfl⟩

namespace Formula
variable (P : Formula m n)

def chart (σ : (Fin 2 → F) → Fin n → F) (y : Axis m → F) : Axis m → F :=
  P.act (P.den (y ∘ Sum.inl))⁻¹ (y ∘ Sum.inl) (σ (y ∘ Sum.inr)) ∘ P.index

def augment (a : Fin n → F) (U : Matrix (Fin n) (Fin 2) F) : Matrix (Axis m) (Axis m) F :=
  fromCols ((P.tangent a).submatrix P.index id) (U.submatrix P.index id)

theorem augment_mulVec (a : Fin n → F) (U : Matrix (Fin n) (Fin 2) F) (u : Axis m → F) :
    P.augment a U *ᵥ u = (P.tangent a *ᵥ (u ∘ Sum.inl) + U *ᵥ (u ∘ Sum.inr)) ∘ P.index := by
  rw [augment,fromCols_mulVec]
  rfl

theorem derivative (σ : (Fin 2 → F) → Fin n → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin n → F)) (hL : HasStrictFDerivAt σ L z)
    (U : Matrix (Fin n) (Fin 2) F) (hU : ∀ u, L u = U *ᵥ u) :
    ∃ M : (Axis m → F) →L[F] (Axis m → F), HasStrictFDerivAt (P.chart σ) M (base m z) ∧
      M.toLinearMap = (P.augment (σ z) U).toLin' := by
  let t := fun i : Fin m => coordinate (base m z) (Sum.inl i)
  let a := sectionJet (m:=m) σ z L hL
  have he : value (base m z) (P.den t) = 1 := by
    rw [P.den_map,show value (base m z) ∘ t = 0 by rfl,P.den_zero]
  let b := P.act (reciprocal (P.den t) (he.trans_ne one_ne_zero)) t a
  obtain ⟨M,hM,h⟩ := HigherWeilJet.derivative (b ∘ P.index)
  refine ⟨M,?_,?_⟩
  · have hc : (fun y i => value y ((b ∘ P.index) i)) = P.chart σ := by
      funext y
      change ((value y) ∘ b) ∘ P.index = _
      unfold b
      rw [P.act_map,value_reciprocal,P.den_map]
      rfl
    exact hc ▸ hM
  · apply LinearMap.ext
    intro u
    funext i
    have hc : dual u ∘ b = P.act
        (1 - inr (P.den (fun j => (inr (u (.inl j)) : TrivSqZeroExt F F))).snd)
        (fun j => inr (u (.inl j))) (dualVector (σ z) (U *ᵥ (u ∘ Sum.inr))) := by
      unfold b
      rw [P.act_map,dual_reciprocal_one (P.den t) he,P.den_map,← hU]
      rfl
    change M u i = (P.augment (σ z) U *ᵥ u) i
    rw [h,P.augment_mulVec]
    change ((dual u ∘ b) (P.index i)).snd = _
    rw [hc]
    exact P.act_dual (u ∘ Sum.inl) (σ z) (U *ᵥ (u ∘ Sum.inr)) (P.index i)

theorem calibrated (σ : (Fin 2 → F) → Fin n → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin n → F)) (hL : HasStrictFDerivAt σ L z)
    (U : Matrix (Fin n) (Fin 2) F) (hU : ∀ u, L u = U *ᵥ u)
    {c : F} (hc : (P.augment (σ z) U).det = c) :
    ∃ M : (Axis m → F) →L[F] (Axis m → F), HasStrictFDerivAt (P.chart σ) M (base m z) ∧
      M.det = c := by
  obtain ⟨M,hM,he⟩ := P.derivative σ z L hL U hU
  refine ⟨M,hM,?_⟩
  change LinearMap.det M.toLinearMap = c
  rw [he,LinearMap.det_toLin',hc]

end Formula
end SelmerRank.HigherWeilDerivative
