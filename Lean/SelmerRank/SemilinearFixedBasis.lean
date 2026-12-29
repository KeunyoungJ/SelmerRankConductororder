import SelmerRank.SemilinearGaloisDescent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Module
open scoped Classical

namespace SelmerRank.SemilinearGaloisAction
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {n : ℕ} (A : SemilinearGaloisAction (K:=K) (L:=L) (V:=Fin n→L))

theorem exists_fixed_basis : ∃ B : Matrix (Fin n) (Fin n) L,
    B.det ≠ 0 ∧ ∀ j σ,A.act σ (fun i=>B i j)=(fun i=>B i j) := by
  let b := Basis.ofSpan (A.fixed_span.ge)
  let : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card (linearIndepOn_empty L id |>.extend (Set.empty_subset A.fixed))=n := by
    rw [←Module.finrank_eq_card_basis b,Module.finrank_pi,Fintype.card_fin]
  let h := Fintype.equivFinOfCardEq hc
  let b' := b.reindex h
  let B : Matrix (Fin n) (Fin n) L := Matrix.of fun i j=>b' j i
  refine ⟨B,?_,?_⟩
  · intro hz
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hsum : ∑ j, v j • b' j = 0 := by
      funext i
      simpa [B,Matrix.mulVec,dotProduct,mul_comm] using congrFun he i
    exact hv (funext fun j=>Fintype.linearIndependent_iff.mp b'.linearIndependent _ hsum j)
  · intro j σ
    have hb : b (h.symm j) ∈ A.fixed := Basis.ofSpan_subset (A.fixed_span.ge) ⟨_,rfl⟩
    change A.act σ (b' j)=b' j
    simpa [b'] using hb σ

end SelmerRank.SemilinearGaloisAction
