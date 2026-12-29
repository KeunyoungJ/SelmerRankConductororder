import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! An isotropic image of at least the square root of the group size
exhausts its annihilator if the rows of the pairing are distinct. -/
set_option autoImplicit false
noncomputable section
open Subgroup
open scoped Classical
namespace SelmerRank.HigherRecord

theorem binary_dual_embedding : ∃ f : Multiplicative (ZMod 2) →* ℂˣ, Function.Injective f := by
  obtain ⟨f,hf⟩ := ZMod.exists_monoidHom_apply_ne_one (M:=ℂ)
    ⟨-1,IsPrimitiveRoot.neg_one 0 (by decide)⟩ (one_ne_zero : (1:ZMod 2) ≠ 0)
  have he (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
    change x.toAdd = 0 ∨ x.toAdd = 1
    generalize x.toAdd = y
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨f,fun x y h => ?_⟩
  rcases he x with rfl|rfl <;> rcases he y with rfl|rfl
  · rfl
  · exact (hf (h.symm.trans (map_one f))).elim
  · exact (hf (h.trans (map_one f))).elim
  · rfl

variable {V G : Type} [Finite V] [Nonempty V] [CommGroup G] [Finite G]

omit [Finite V] [Nonempty V] in
theorem binary_annihilator_bound (B : V → G →* Multiplicative (ZMod 2))
    (hB : Function.Injective B) :
    Nat.card V ≤ (⨅ d, (B d).ker).index := by
  let H := ⨅ d, (B d).ker
  obtain ⟨f,hf⟩ := binary_dual_embedding
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ).some
  let g (d : V) := QuotientGroup.lift H (B d) (iInf_le (fun a => (B a).ker) d)
  rw [index_eq_card]
  apply Nat.card_le_card_of_injective (fun d => e (f.comp (g d)))
  intro a b he
  apply hB
  ext x
  exact hf (DFunLike.congr_fun (e.injective he) (QuotientGroup.mk x))

theorem binary_isotropic_surjective (i : V → G) (B : V → G →* Multiplicative (ZMod 2))
    (hi : Function.Injective i) (hB : Function.Injective B)
    (hiso : ∀ d a, B d (i a) = 1) (hc : Nat.card G ≤ Nat.card V ^ 2)
    (x : G) (hx : ∀ d, B d x = 1) : x ∈ Set.range i := by
  let H := ⨅ d, (B d).ker
  let j : V → H := fun a => ⟨i a,mem_iInf.mpr (fun d => hiso d a)⟩
  have hj : Function.Injective j := fun _ _ h => hi (congrArg Subtype.val h)
  have h : Nat.card H ≤ Nat.card V := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=V))
    rw [←sq]
    exact (Nat.mul_le_mul_right _ (binary_annihilator_bound B hB)).trans
      (H.index_mul_card.le.trans hc)
  obtain ⟨a,ha⟩ := (hj.bijective_of_nat_card_le h).2 ⟨x,mem_iInf.mpr hx⟩
  exact ⟨a,congrArg Subtype.val ha⟩

end SelmerRank.HigherRecord
