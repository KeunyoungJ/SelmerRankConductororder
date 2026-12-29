import SelmerRank.HigherLowNonrational
import SelmerRank.HigherLowCartan
import SelmerRank.HigherGoodPlace
import SelmerRank.HigherQuadricStep

/-! Smooth reduction of a pencil and lifting using an invertible
two-column minor of the Jacobian. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

def FisherSillsQuadricSmoothPoint (k : Type) [Field k] [Finite k] : Prop :=
  2 ≠ (0:k) → ∀ Q P : Matrix (Fin 4) (Fin 4) k, Q.transpose = Q → P.transpose = P →
    (∀ x y : AlgebraicClosure k, x ≠ 0 ∨ y ≠ 0 →
      3 ≤ (x • Q.map (algebraMap k (AlgebraicClosure k)) +
        y • P.map (algebraMap k (AlgebraicClosure k))).rank) →
    ∃ t : Fin 4 → k, t ≠ 0 ∧ t ⬝ᵥ (Q *ᵥ t) = 0 ∧ t ⬝ᵥ (P *ᵥ t) = 0 ∧
      ∃ i j, (Q *ᵥ t) i * (P *ᵥ t) j - (Q *ᵥ t) j * (P *ᵥ t) i ≠ 0

theorem low_expand {R : Type} [CommRing R] (Q : Matrix (Fin 4) (Fin 4) R)
    (hQ : Q.transpose = Q) (s : Fin 2 → Fin 4) (u : Fin 4 → R) (w : Fin 2 → R) :
    let E := Matrix.of (fun i j => if i = s j then (1:R) else 0)
    let t := u + E *ᵥ w
    t ⬝ᵥ (Q *ᵥ t) = u ⬝ᵥ (Q *ᵥ u) + (∑ j, 2 * (Q *ᵥ u) (s j) * w j) +
      w ⬝ᵥ ((Q.submatrix s s) *ᵥ w) := by
  intro E t
  have he : E.transpose * Q * E = Q.submatrix s s := by
    ext i j
    simp [Matrix.mul_apply,E,Matrix.submatrix_apply]
  have hd : w ⬝ᵥ ((Q.submatrix s s) *ᵥ w) = (E *ᵥ w) ⬝ᵥ (Q *ᵥ (E *ᵥ w)) := by
    rw [←he,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  have ha : (E *ᵥ w) ⬝ᵥ (Q *ᵥ u) = ∑ j, (Q *ᵥ u) (s j) * w j := by
    rw [dotProduct_comm,dotProduct_mulVec]
    simp [vecMul,dotProduct,E,mul_comm]
  have hb : u ⬝ᵥ (Q *ᵥ (E *ᵥ w)) = (E *ᵥ w) ⬝ᵥ (Q *ᵥ u) := by
    rw [dotProduct_mulVec,←transpose_transpose Q,vecMul_transpose,transpose_transpose,hQ,
      dotProduct_comm]
  dsimp only [t]
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hb,ha,hd]
  simp only [two_mul,add_mul,Finset.sum_add_distrib]
  abel

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem low_smooth_lift (Q : Fin 2 → Matrix (Fin 4) (Fin 4) O)
    (hQ : ∀ i, (Q i).transpose = Q i) (t : Fin 4 → k) (ht : t ≠ 0)
    (h : ∀ i, t ⬝ᵥ ((Q i).map φ *ᵥ t) = 0) (s : Fin 2 → Fin 4)
    (hj : (Matrix.of fun i j => 2 * ((Q i).map φ *ᵥ t) (s j)).det ≠ 0) :
    ∃ y : Fin 4 → O, y ≠ 0 ∧ ∀ i, y ⬝ᵥ (Q i *ᵥ y) = 0 := by
  choose u hu using fun i => IsLocalRing.residue_surjective (R:=O) (t i)
  have hu' : φ ∘ u = t := funext hu
  let J := Matrix.of (fun i j => 2 * (Q i *ᵥ u) (s j))
  have hd : φ J.det ≠ 0 := by
    rw [RingHom.map_det]
    have he : J.map φ = Matrix.of fun i j => 2 * ((Q i).map φ *ᵥ t) (s j) := by
      ext i j
      simp only [Matrix.map_apply,J,of_apply,map_mul,map_ofNat,RingHom.map_mulVec,hu']
    change (J.map φ).det ≠ 0
    rwa [he]
  have hd' : J.det ≠ 0 := fun he => hd (by rw [he,map_zero])
  have ho : localNatOrder v J.det = 0 := by
    by_contra he
    apply hd
    rw [IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one,order_iff v _ hd']
    omega
  have hb (i : Fin 2) : u ⬝ᵥ (Q i *ᵥ u) ∈ localResidueIdeal v (2*localNatOrder v J.det+1) := by
    rw [ho,localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,RingHom.map_dotProduct,hu']
    have he : φ ∘ (Q i *ᵥ u) = (Q i).map φ *ᵥ t := by
      rw [←hu']
      exact funext (RingHom.map_mulVec φ _ _)
    rw [he]
    exact h i
  obtain ⟨w,hw,hw'⟩ := quadratic_lift v _ J (fun i => (Q i).submatrix s s) hd' hb
  let E := Matrix.of (fun i j => if i = s j then (1:O) else 0)
  refine ⟨u + E *ᵥ w,?_,fun i => ?_⟩
  · have hz : φ ∘ w = 0 := by
      ext i
      rw [Function.comp_apply,Pi.zero_apply,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
      simpa [ho] using hw i
    intro he
    apply ht
    ext i
    have hy := congrArg φ (congrFun he i)
    rw [Pi.add_apply,Pi.zero_apply,map_add,map_zero,hu,RingHom.map_mulVec,hz,mulVec_zero,Pi.zero_apply,add_zero] at hy
    exact hy
  · exact (low_expand (Q i) (hQ i) s u w).trans (hw' i)


theorem low_smooth (hF : FisherSillsQuadricSmoothPoint k)
    (hv : v ∉ wildPlaces K) (x : Fin 20 → O)
    (hx : quadricDiscriminant x ≠ 0) (ho : localNatOrder v (quadricDiscriminant x) ≤ 1) :
    ∃ y : Fin 4 → O, y ≠ 0 ∧ ∀ i, y ⬝ᵥ (quadricTensor x i *ᵥ y) = 0 := by
  rw [mem_wildPlaces] at hv
  have h₂ := tameResidue_two_ne_zero v hv
  have h₃ := tameResidue_three_ne_zero v hv
  have hd : quadricDiscriminant x ∉ localResidueIdeal v 2 := by
    rw [order_iff v _ hx]
    omega
  let Q := quadricTensor x
  have hs (i : Fin 2) : ((Q i).map φ).transpose = (Q i).map φ :=
    congrArg (fun M => Matrix.map M φ) (quadricTensor_symmetric x i)
  obtain ⟨t,ht,hq,hp,i,j,hij⟩ := hF h₂ _ _ (hs 0) (hs 1)
    (low_rank_pencil v h₂ h₃ _ _ hd)
  refine low_smooth_lift v Q (quadricTensor_symmetric x) t ht
    (fun i => ?_) ![i,j] ?_
  · fin_cases i
    · exact hq
    · exact hp
  · rw [Matrix.det_fin_two]
    change 2 * ((Q 0).map φ *ᵥ t) i * (2 * ((Q 1).map φ *ᵥ t) j) -
      2 * ((Q 0).map φ *ᵥ t) j * (2 * ((Q 1).map φ *ᵥ t) i) ≠ 0
    convert mul_ne_zero (pow_ne_zero 2 h₂) hij using 1
    ring

theorem actual_low_four (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K →
    FisherSillsQuadricSmoothPoint (LocalResidue v)) : LowFour K := by
  intro v hv x hx ho
  refine ⟨?_,fun _ => low_quadric_projective v x hx ho⟩
  obtain ⟨u,hu,h⟩ := low_smooth v (hF v hv) hv x hx ho
  let ψ := (LocalIntegers v).subtype
  refine ⟨ψ ∘ u,?_,fun i => ?_⟩
  · intro he
    apply hu
    apply funext
    intro j
    apply Subtype.ext
    change ψ (u j) = ψ 0
    exact (congrFun he j).trans (map_zero ψ).symm
  · have hm : quadricTensor (ψ ∘ x) i = (quadricTensor x i).map ψ := by
      unfold quadricTensor
      rw [show ψ ∘ x = (fun i => ψ (x i)) from rfl,quadricCoordinates_map]
      split <;> rfl
    rw [hm,show (quadricTensor x i).map ψ *ᵥ (ψ ∘ u) = ψ ∘ (quadricTensor x i *ᵥ u) from
      funext fun j => (ψ.map_mulVec _ _ j).symm,←ψ.map_dotProduct,h,map_zero]

end SelmerRank.HigherRecord
