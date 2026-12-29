import SelmerRank.HigherQuadricFiveField
import SelmerRank.HigherQuadricVertices
import SelmerRank.QuarticLowDiscSolubility

/-! In the discriminant orders zero and one, the nonsquare pencil
obstruction would make the reduced resolvent a scalar square. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem quadric_depressed_obstruction (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k))
    (f : BinaryQuartic O) (ha : (f.map φ).a₀ ≠ 0) (hns : ¬IsSquare (f.map φ).a₀)
    (hn : ∀ t : k, (f.map φ).affinePolynomial.eval t ≠ 0 →
      ¬IsSquare ((f.map φ).affinePolynomial.eval t))
    (hr : ∀ t : k, (f.map φ).affinePolynomial.eval t = 0 →
      (f.map φ).affinePolynomial.derivative.eval t = 0) :
    f.discInvariant ∈ localResidueIdeal v 2 := by
  let : Fintype k := Fintype.ofFinite k
  have hchar : ringChar k ≠ 2 := by
    intro he
    exact h₂ (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [he]))
  have h₄ : (4:k) ≠ 0 := by rw [show (4:k) = 2^2 by ring]; exact pow_ne_zero _ h₂
  let w := - (f.map φ).a₁ / (4*(f.map φ).a₀)
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective (R:=O) w
  rw [←BinaryQuartic.translate_discInvariant f b]
  apply low_residue_square
  rw [BinaryQuartic.translate_map,hb]
  have hh : ((f.map φ).translate w).a₁ = 0 := by
    simp only [BinaryQuartic.translate,BinaryQuartic.substitute,w]
    field_simp
    ring
  refine depressed_square h₂ h₃ hchar _ (by simpa [BinaryQuartic.translate,BinaryQuartic.substitute] using ha)
    hh (by simpa [BinaryQuartic.translate,BinaryQuartic.substitute] using hns) ?_ ?_
  · intro t h
    rw [←BinaryQuartic.translate_a4,BinaryQuartic.translate_add,BinaryQuartic.translate_a4] at h ⊢
    exact hn _ h
  · intro t h
    rw [←BinaryQuartic.translate_a4,BinaryQuartic.translate_add,BinaryQuartic.translate_a4] at h
    rw [←BinaryQuartic.translate_a3,BinaryQuartic.translate_add,BinaryQuartic.translate_a3]
    exact hr _ h

variable [hk : Fintype (LocalResidue v)]

theorem quadric_pencil_obstruction (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k))
    (Q P : Matrix (Fin 4) (Fin 4) O) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ∉ localResidueIdeal v 2)
    (ha : ((quadricResolventQuartic Q P).map φ).a₀ ≠ 0)
    (hs : ∀ x ∈ @commonZeros (LocalResidue v) _ hk (Q.map φ) (P.map φ), x ≠ 0 →
      ∀ i j, (Q.map φ *ᵥ x) i * (P.map φ *ᵥ x) j - (Q.map φ *ᵥ x) j * (P.map φ *ᵥ x) i = 0) :
    False := by
  have hchar : ringChar k ≠ 2 := by
    intro he
    exact h₂ (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [he]))
  have hq : (Q.map φ).transpose = Q.map φ := congrArg (fun M => M.map φ) hQ
  have hp : (P.map φ).transpose = P.map φ := congrArg (fun M => M.map φ) hP
  have hr : ∀ u, 3 ≤ (pencilMember (Q.map φ) (P.map φ) u).rank := by
    intro u
    by_contra! he
    apply hd
    cases u with
    | none => exact low_rank_disc v h₂ h₃ Q P (Nat.le_of_lt_succ he)
    | some t => exact low_rank_rational v h₂ h₃ Q P t (Nat.le_of_lt_succ he)
  have h := vertex_nonsquare h₂ h₃ hchar _ _ hq hp hr hs
  rw [←quadricResolventQuartic_map] at h
  exact hd (quadric_depressed_obstruction v h₂ h₃ _ ha (h.1 ha) h.2.1 h.2.2)


theorem low_quadric_smooth_residue (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k))
    (Q P : Matrix (Fin 4) (Fin 4) O) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ∉ localResidueIdeal v 2) :
    ∃ x : Fin 4 → k, x ≠ 0 ∧ x ⬝ᵥ (Q.map φ *ᵥ x) = 0 ∧ x ⬝ᵥ (P.map φ *ᵥ x) = 0 ∧
      ∃ i j, (Q.map φ *ᵥ x) i * (P.map φ *ᵥ x) j - (Q.map φ *ᵥ x) j * (P.map φ *ᵥ x) i ≠ 0 := by
  let f := quadricResolventQuartic Q P
  have ht : ∃ t : k, (f.map φ).affinePolynomial.eval t ≠ 0 := by
    by_contra! he
    exact quartic_low_disc_residue_ne v f hd
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id he
        ((f.map φ).affinePolynomial_degree_le.trans_lt (tame_card_more_four h₂ h₃)))
  obtain ⟨t,ht⟩ := ht
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=O) t
  let R := u • Q + P
  have hR : R.transpose = R := by rw [show R = _ from rfl,transpose_add,transpose_smul,hQ,hP]
  have hD : (quadricResolventQuartic R Q).discInvariant ∉ localResidueIdeal v 2 := by
    intro he
    apply hd
    apply low_row_change v Q P u 1 1 0 (by simp)
    rw [one_smul,one_smul,zero_smul,add_zero]
    exact he
  have hA : ((quadricResolventQuartic R Q).map φ).a₀ ≠ 0 := by
    rw [BinaryQuartic.affinePolynomial_eval,show f = _ from rfl,quadricResolventQuartic_map,
      quadricResolventQuartic_eval,quadricResolvent,one_smul] at ht
    rw [quadricResolventQuartic_map,resolvent_a0]
    have h : R.map φ = t • Q.map φ + P.map φ := by
      ext i j
      simp [R,hu]
    rwa [h]
  by_contra! hs
  apply quadric_pencil_obstruction v h₂ h₃ R Q hR hQ hD hA
  intro x hx hn i j
  have hr : R.map φ = t • Q.map φ + P.map φ := by
    ext i j
    simp [R,hu]
  obtain ⟨h₁,h₂x⟩ := (Finset.mem_filter.mp hx).2
  rw [hr,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,h₂x,mul_zero,zero_add] at h₁
  rw [hr,add_mulVec,smul_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination hs x hn h₂x h₁ j i


omit hk in
theorem low_quadric_smooth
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
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨t,ht,hq,hp,i,j,hij⟩ := low_quadric_smooth_residue v h₂ h₃ _ _
    (quadricTensor_symmetric x 0) (quadricTensor_symmetric x 1) hd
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

omit hk in
theorem low_four_direct : LowFour K := by
  intro v hv x hx ho
  refine ⟨?_,fun _ => low_quadric_projective v x hx ho⟩
  obtain ⟨u,hu,h⟩ := low_quadric_smooth v hv x hx ho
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

