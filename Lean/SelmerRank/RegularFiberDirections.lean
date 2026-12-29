import SelmerRank.CubicSmoothCosets
import SelmerRank.QuadricSmoothCosets
import SelmerRank.PfaffianSmoothCosets
import SelmerRank.QuadricWedgeIdentity
import SelmerRank.PfaffianWedgeIdentity
import SelmerRank.RegularPolynomialFiber
import SelmerRank.InvariantDualDerivative
import SelmerRank.MatrixSLChartDerivative
import SelmerRank.MatrixSpanCentralAction
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {n r c : ℕ} {k : Type} [Field k]

def fiberDualDerivative {R : Type} [CommRing R] (φ : R →+* k)
    (y : Fin n → TrivSqZeroExt k k) (p : MvPolynomial (Fin n) R) : k :=
  (eval₂ ((inlHom k k).comp φ) y p).snd

theorem regularFiber_dual_jacobian {R : Type} [CommRing R]
    (p : Fin n → MvPolynomial (Fin n) R) (φ : R →+* k)
    (x : Fin n → k) (e : Fin r ⊕ Fin c ≃ Fin n)
    (T : Matrix (Fin r) (Fin r) k) (hT : T.det ≠ 0)
    (hL : ∀ j : Fin r, ∃ y : Fin n → TrivSqZeroExt k k,
      (∀ i, (y i).fst = x i) ∧
      (∀ i, fiberDualDerivative φ y (p (e (Sum.inl i))) = T i j) ∧
      (∀ i, fiberDualDerivative φ y (p (e (Sum.inr i))) = 0))
    (hD : ∀ j : Fin c, ∃ y : Fin n → TrivSqZeroExt k k,
      (∀ i, (y i).fst = x i) ∧
      (∀ i, fiberDualDerivative φ y (p (e (Sum.inr i))) = if i=j then 1 else 0)) :
    (Matrix.of fun i j => eval x (pderiv j (MvPolynomial.map φ (p i)))).det ≠ 0 := by
  let J := Matrix.of fun i j => eval x (pderiv j (MvPolynomial.map φ (p i)))
  intro hz
  obtain ⟨v,hv,hvJ⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  have hh (y : Fin n → TrivSqZeroExt k k) (hy : ∀ i,(y i).fst=x i) :
      (∑ i, v (e (Sum.inl i)) * fiberDualDerivative φ y (p (e (Sum.inl i)))) +
      (∑ i, v (e (Sum.inr i)) * fiberDualDerivative φ y (p (e (Sum.inr i)))) = 0 := by
    let z := fun i => (y i).snd
    have he : y = dualVector x z := by
      funext i
      exact TrivSqZeroExt.ext (hy i) rfl
    have hd (i : Fin n) : (J *ᵥ z) i = fiberDualDerivative φ y (p i) := by
      unfold fiberDualDerivative
      rw [he,←MvPolynomial.eval₂_map,eval_dualVector_snd]
      rfl
    have hup : v ⬝ᵥ (J *ᵥ z)=0 := by
      rw [Matrix.dotProduct_mulVec,show v ᵥ* J=0 from hvJ,zero_dotProduct]
    rw [dotProduct,←Equiv.sum_comp e,Fintype.sum_sum_type] at hup
    simp_rw [hd] at hup
    exact hup
  let w := fun i => v (e (Sum.inl i))
  have hw : w ᵥ* T=0 := by
    funext j
    obtain ⟨y,hy,hl,hr⟩ := hL j
    have h := hh y hy
    simp only [hl,hr,mul_zero,Finset.sum_const_zero,add_zero] at h
    exact h
  have h0 : w=0 := by
    by_contra he
    exact hT (Matrix.exists_vecMul_eq_zero_iff.mp ⟨w,he,hw⟩)
  have h0' (i : Fin r) : v (e (Sum.inl i)) = 0 := congrFun h0 i
  apply hv
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact h0' j
  | inr j =>
    obtain ⟨y,hy,hr⟩ := hD j
    have h := hh y hy
    simpa [h0',hr,mul_ite] using h

theorem regularFiber_code_list {R : Type} [CommRing R]
    (p : Fin n → MvPolynomial (Fin n) R) (e : Fin r ⊕ Fin c ≃ Fin n) :
    ∃ M : ℕ, ∀ {k S : Type} [Field k] (φ : R →+* k) (f : S → Fin n → k)
      (b : Fin n → k) (T : Matrix (Fin r) (Fin r) k), T.det ≠ 0 →
      (∀ s i,eval (f s) (MvPolynomial.map φ (p i))=b i) →
      (∀ s,∀ j : Fin r, ∃ y : Fin n → TrivSqZeroExt k k,
        (∀ i, (y i).fst = f s i) ∧
        (∀ i, fiberDualDerivative φ y (p (e (Sum.inl i))) = T i j) ∧
        (∀ i, fiberDualDerivative φ y (p (e (Sum.inr i))) = 0)) →
      (∀ s,∀ j : Fin c, ∃ y : Fin n → TrivSqZeroExt k k,
        (∀ i, (y i).fst = f s i) ∧
        (∀ i, fiberDualDerivative φ y (p (e (Sum.inr i))) = if i=j then 1 else 0)) →
      ∃ L : Finset S, L.card ≤ M ∧ ∀ s,∃ t ∈ L, f s=f t := by
  obtain ⟨M,hM⟩ := regularFiber_bound p
  refine ⟨M,?_⟩
  intro k S _ φ f b T hT hb hl hr
  have hbound (A : Finset (Fin n → k)) (hA : (A:Set (Fin n→k)) ⊆ Set.range f) :
      A.card ≤ M := by
    apply hM φ b A
    · intro x hx
      obtain ⟨s,rfl⟩ := hA hx
      exact hb s
    · intro x hx
      obtain ⟨s,rfl⟩ := hA hx
      exact regularFiber_dual_jacobian p φ (f s) e T hT (hl s) (hr s)
  have hfin : (Set.range f).Finite := by
    by_contra h
    obtain ⟨A,hA,hc⟩ := Set.Infinite.exists_subset_card_eq h (M+1)
    have := hbound A hA
    omega
  let U := hfin.toFinset
  have hm (x : Fin n→k) : x ∈ U ↔ x ∈ Set.range f := hfin.mem_toFinset
  choose u hu using fun z : U => (hm z.val).mp z.property
  refine ⟨U.attach.image u, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_attach]
    exact hbound U (fun _ h => (hm _).mp h)
  · intro s
    let z : U := ⟨f s,(hm _).mpr ⟨s,rfl⟩⟩
    exact ⟨u z, Finset.mem_image.mpr ⟨z,Finset.mem_attach _ _,rfl⟩,(hu z).symm⟩

end SelmerRank
