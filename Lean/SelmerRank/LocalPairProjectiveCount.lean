import SelmerRank.LocalConstrainedPairCoset

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localPairProjectiveCosets_card (m n d : ℕ)
    (S : Set (LocalProjectiveMatrixCoset v m×LocalProjectiveMatrixCoset v n))
    (hS : ∀ p∈S,p.1∈boundedLocalProjectiveMatrixCosets v m d ∧
      p.2∈boundedLocalProjectiveMatrixCosets v n d) :
    Finite S ∧ Nat.card S≤v.asIdeal.absNorm^((m+m*m+n+n*n)*d) := by
  obtain ⟨hfin,hcount⟩ := boundedLocalProjectiveMatrixCosets_card v m d
  obtain ⟨hfin',hcount'⟩ := boundedLocalProjectiveMatrixCosets_card v n d
  let := hfin
  let := hfin'
  let T := boundedLocalProjectiveMatrixCosets v m d×boundedLocalProjectiveMatrixCosets v n d
  let f : S→T := fun p=> (⟨p.val.1,(hS p.val p.property).1⟩,⟨p.val.2,(hS p.val p.property).2⟩)
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x : T=>x.1.val) he) (congrArg (fun x : T=>x.2.val) he)
  let : Finite S := Finite.of_injective f hf
  refine ⟨inferInstance,(Nat.card_le_card_of_injective f hf).trans ?_⟩
  dsimp only [T]
  rw [Nat.card_prod]
  exact (Nat.mul_le_mul hcount hcount').trans_eq (by rw [← pow_add]; congr 1; ring)

end SelmerRank
