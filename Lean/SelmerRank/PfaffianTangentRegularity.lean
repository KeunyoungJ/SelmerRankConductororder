import SelmerRank.PfaffianSmoothCosets
import SelmerRank.PfaffianWeilTangent
import SelmerRank.PfaffianTangentPolynomial

/-! Smooth arrival supplies a full rank tangent matrix over the local field. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.PfaffianRegularity
open PfaffianWeilTangent
variable {F : Type} [Field F]

theorem regular (x : Fin 50 → F) (J : Fin 48 → Fin 50)
    (h : ((pfaffianTangentMatrix x).submatrix J id).det ≠ 0) (z : PfaffianWeilTangent.Pair F)
    (ht : z.1.trace = 0) (hu : z.2.trace = 0) (hz : PfaffianWeilTangent.vec x z = 0) : z = 0 := by
  obtain ⟨c,hc⟩ := chart_span z ht hu
  have hv := vec_sum x c chart
  rw [hc,hz] at hv
  have he : ((pfaffianTangentMatrix x).submatrix J id) *ᵥ c = 0 := by
    funext i
    have e := congrFun hv (J i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vec_chart,Pi.zero_apply] at e
    simpa only [mulVec,dotProduct,submatrix_apply,id_eq,mul_comm,Pi.zero_apply] using e.symm
  have hc' : c = 0 := (mulVec_injective_of_det_ne_zero h)
    (he.trans (mulVec_zero _).symm)
  rw [←hc,hc']
  simp

theorem kernel [CharZero F] (x : Fin 50 → F) (J : Fin 48 → Fin 50)
    (h : ((pfaffianTangentMatrix x).submatrix J id).det ≠ 0) (z : PfaffianWeilTangent.Pair F)
    (ht : dχ z = 0) (hz : PfaffianWeilTangent.vec x z = 0) : ∃ a : F, z = a • center := by
  let a := z.2.trace / 5
  have e : z - a • center = 0 := by
    apply regular x J h
    · rw [Prod.fst_sub,Prod.smul_fst,trace_sub,trace_smul,trace_center.1,smul_eq_mul]
      unfold dχ at ht
      unfold a
      linear_combination ht
    · rw [Prod.snd_sub,Prod.smul_snd,trace_sub,trace_smul,trace_center.2,smul_eq_mul]
      unfold a
      ring
    · rw [vec_mod,hz]
  exact ⟨a,sub_eq_zero.mp e⟩

variable {K : Type} [Field K] [NumberField K]

theorem arrival (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ N : ℕ, ∀ (v : FinitePrime K),
      (30:LocalResidue v)≠0 → (1296:LocalResidue v)≠0 → (46656:LocalResidue v)≠0 →
      N<Nat.card (LocalResidue v) → ∀ b : Fin 50 → LocalIntegers v,
      (pfaffianScaledDiscriminantData hD).eval (IsLocalRing.residue (LocalIntegers v) ∘ b) = 0 →
      ¬(pfaffianScaledDiscriminantData hD).singular (IsLocalRing.residue (LocalIntegers v) ∘ b) →
      ∃ J : Fin 48 → Fin 50, ((pfaffianTangentMatrix ((LocalIntegers v).subtype ∘ b)).submatrix J id).det ≠ 0 := by
  obtain ⟨N,hN⟩ := pfaffian_smoothArrival_minor hInv hD N₀
  refine ⟨N,fun v h₁ h₂ h₃ hq b hz hs => ?_⟩
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hq
  obtain ⟨_,_,_,J,_,_,hJ,_⟩ := hN h₁ h₂ h₃ hq _ hz hs
  refine ⟨J,fun he => hJ ?_⟩
  let T := (pfaffianTangentMatrix b).submatrix J id
  have hx : T.det = 0 := by
    apply Subtype.ext
    change (LocalIntegers v).subtype T.det = 0
    rw [RingHom.map_det]
    change ((pfaffianTangentMatrix b).map (LocalIntegers v).subtype |>.submatrix J id).det = 0
    rw [pfaffianTangentMatrix_map]
    exact he
  have hy := congrArg (IsLocalRing.residue (LocalIntegers v)) hx
  rw [map_zero,RingHom.map_det] at hy
  change ((pfaffianTangentMatrix b).map (IsLocalRing.residue (LocalIntegers v)) |>.submatrix J id).det = 0 at hy
  rw [pfaffianTangentMatrix_map] at hy
  exact hy

end SelmerRank.PfaffianRegularity
