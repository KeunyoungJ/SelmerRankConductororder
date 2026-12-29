import SelmerRank.HigherBadPowers
import SelmerRank.CubicSectionBox

/-! Apply the two-prime variance bound to the integral basis
coordinates of a vector of arbitrary dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField Finset
open scoped Classical NumberField BigOperators
namespace SelmerRank.HigherRecord
open CubicVariance HomogeneousDiscriminant

namespace ResidueBox
variable (K : Type) [Field K] [NumberField K] (d : ℕ)

abbrev Index := Fin d × Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def coords (x : Fin d → 𝓞 K) (i : Index K d) : ℤ :=
  (NumberField.RingOfIntegers.basis K).repr (x i.1) i.2

theorem index_card : Fintype.card (Index K d) = d * Module.finrank ℚ K := by
  rw [Fintype.card_prod,Fintype.card_fin,Module.finrank_eq_card_basis (integralBasis K)]

def coordsEquiv : (Fin d → 𝓞 K) ≃+ (Index K d → ℤ) where
  toFun := coords K d
  invFun z i := (NumberField.RingOfIntegers.basis K).equivFun.symm (fun j => z (i,j))
  left_inv x := by
    funext i
    exact (NumberField.RingOfIntegers.basis K).equivFun.symm_apply_apply (x i)
  right_inv z := by
    funext i
    exact congrFun ((NumberField.RingOfIntegers.basis K).equivFun.apply_symm_apply
      (fun j => z (i.1,j))) i.2
  map_add' x y := by ext i; simp [coords]

variable {p : ℕ}

def reduction (v : FinitePrime K) :
    (Index K d → ℤ) →+ (Fin d → (𝓞 K ⧸ v.asIdeal)) where
  toFun z i := Ideal.Quotient.mk v.asIdeal ((coordsEquiv K d).symm z i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem reduction_coords (v : FinitePrime K) (x : Fin d → 𝓞 K) :
    reduction K d v (coords K d x) = fun i => Ideal.Quotient.mk v.asIdeal (x i) := by
  change reduction K d v (coordsEquiv K d x) = _
  ext i
  simp [reduction]

theorem reduction_surjective (v : FinitePrime K) : Function.Surjective (reduction K d v) := by
  intro y
  choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
  exact ⟨coords K d x,(reduction_coords K d v x).trans (funext hx)⟩

theorem reduction_probe (v : FinitePrime K) (hp : (p:𝓞 K) ∈ v.asIdeal)
    (A : Set (Fin d → (𝓞 K ⧸ v.asIdeal)))
    (hA : 64*A.ncard ≤ 63*(Nat.card (𝓞 K ⧸ v.asIdeal))^d) (T : Finset (Fin d → 𝓞 K))
    (hT : ∀ x ∈ T, (fun i => Ideal.Quotient.mk v.asIdeal (x i)) ∈ A) :
    ∃ a : Probe (Index K d) p, ∀ z ∈ T.image (coords K d), a.red z ∈ a.A := by
  let : Finite (𝓞 K ⧸ v.asIdeal) :=
    Finite.of_equiv (LocalResidue v) (localResidueFieldEquiv v).symm.toEquiv
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hz : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
    rw [←map_natCast (Ideal.Quotient.mk v.asIdeal),Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hk (y : Fin d → (𝓞 K ⧸ v.asIdeal)) : p • y = 0 := by
    ext i
    rw [Pi.smul_apply,nsmul_eq_mul,hz,zero_mul,Pi.zero_apply]
  have hs : 64*A.toFinset.card ≤ 63*Fintype.card (Fin d → (𝓞 K ⧸ v.asIdeal)) := by
    rw [Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card]
    rw [←Set.ncard_eq_toFinset_card']
    exact hA
  refine ⟨⟨_,reduction K d v,reduction_surjective K d v,hk,A.toFinset,hs⟩,?_⟩
  intro z hz'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz'
  change reduction K d v (coords K d x) ∈ A.toFinset
  rw [Set.mem_toFinset,reduction_coords]
  exact hT x hx

/-- One residue field above each rational prime suffices. The
constant depends on the degree and the fixed lower cutoff only. -/
theorem integral_bound (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ T : Finset (Fin d → 𝓞 K),
      (∀ x ∈ T, ∀ i, |(coords K d x i : ℝ)| ≤ B) →
      (∀ p : ℕ, p.Prime → L ≤ p → (p:ℝ) ≤ B^(1/4:ℝ) →
        ∃ v : FinitePrime K, (p:𝓞 K) ∈ v.asIdeal ∧
        ∃ A : Set (Fin d → (𝓞 K ⧸ v.asIdeal)),
          64*A.ncard ≤ 63*(Nat.card (𝓞 K ⧸ v.asIdeal))^d ∧
          ∀ x ∈ T, (fun i => Ideal.Quotient.mk v.asIdeal (x i)) ∈ A) →
      (T.card:ℝ) ≤ C * B^((d:ℝ)*(Module.finrank ℚ K:ℝ) - 1/8:ℝ) := by
  refine ⟨(69632 + 16*(L:ℝ) + 32) * 6^Fintype.card (Index K d),by positivity,?_⟩
  intro B hB T hT h
  have hb (z) (hz : z ∈ T.image (coords K d)) (i) : |(z i : ℝ)| ≤ B := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact hT x hx i
  have hq (p : ℕ) (hp : p.Prime) (hl : L ≤ p) (hu : (p:ℝ) ≤ B^(1/4:ℝ)) :
      ∃ a : Probe (Index K d) p, ∀ z ∈ T.image (coords K d), a.red z ∈ a.A := by
    obtain ⟨v,hv,A,hA,ha⟩ := h p hp hl hu
    exact reduction_probe K d v hv A hA T ha
  have he := integer_bound (Index K d) L B hB (T.image (coords K d)) hb hq
  have hi : Function.Injective (coords K d) := (coordsEquiv K d).injective
  rw [Finset.card_image_of_injective T hi,index_card,Nat.cast_mul] at he
  rw [index_card]
  exact he

end ResidueBox

end SelmerRank.HigherRecord
