import SelmerRank.HigherPfaffianNodeCyclic

/-! Local solubility at a simple discriminant zero, by a smooth residue point and the integral lifting lemma. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

theorem node_marked_nonzero (x : Fin 50 → F) (hm : NodeMarked x) (hs : NodeSimple x) :
    pfaffianCoordinateMatrices x 0 ≠ 0 := by
  intro hz
  have hM : pfaffianCoordinateMatrices x 0 = pivotMatrix 0 := by
    rw [hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pivotMatrix]
  have hd (i : N) : nodeDerivative x i 0 = 0 := by
    rw [node_derivative_first x 0 hM,zero_smul]
  have hk : pfaffianDiscriminantMatrix x *ᵥ Pi.single 1 1 = 0 := by
    rw [mulVec_single_one]
    funext i
    change pfaffianDiscriminantMatrix x i 1 = 0
    rw [pfaffianDiscriminantMatrix]
    split
    · rw [orderedQuadraticCoeff,show pfaffianQuadraticMonomial 1 = (0,1) from rfl,
        ite_eq_right (by decide : (0:N) ≠ 1),add_comm,←pfaffianDerivativeCoefficient]
      exact congrFun (hd 1) _
    · rw [orderedQuadraticCoeff,show pfaffianQuadraticMonomial 1 = (0,1) from rfl,
        ite_eq_right (by decide : (0:N) ≠ 1),node_omega_contraction,node_omega_contraction]
      simp [hd]
  have hu := node_kernel_axis _ (node_simple_adj x hs) ((node_marked_iff x).mp hm)
    (Pi.single 1 1) hk (by simp)
  exact (one_ne_zero : (1:F) ≠ 0) (by simpa using congrFun hu 1)

theorem node_smooth (x : Fin 50 → F) (h₂ : (2:F) ≠ 0) (hx : pfaffianDiscriminant x = 0)
    (hs : NodeSimple x) : NodeSmooth x := by
  obtain ⟨k,r,hr⟩ := node_column_nonzero x (node_simple_adj x hs)
  obtain ⟨G,hg,hc⟩ := node_basis _ hr
  have hm : NodeMarked (pfaffianVectorTransform x G 1) := node_kernel_change x hx h₂ G 1 hg k r hc
  have h' := node_simple_change h₂ x hs G 1 hg (by simp)
  obtain ⟨A,B,ha,hb,he⟩ := node_smooth_of_marked _ h₂ hm h' (node_marked_nonzero _ hm h')
  refine ⟨G*A,B,by rw [det_mul]; exact mul_ne_zero hg ha,hb,?_⟩
  rw [← show (1:M)*B = B by simp,←pfaffianVectorTransform_mul_two_ne_zero h₂]
  exact he


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
local notation "ι" => ValuationSubring.subtype (LocalIntegers v)

theorem node_residue_unit (z : O) (h : φ z ≠ 0) : z ≠ 0 ∧ localNatOrder v z = 0 := by
  refine ⟨fun e => h (by rw [e,map_zero]),Nat.eq_zero_of_not_pos fun hp => h ?_⟩
  rw [IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one,localResidueIdeal_iff]
  exact Or.inr hp

theorem node_smooth_lift (x : Fin 50 → O) (h : NodeSmooth (φ ∘ x)) :
    HigherLocalModels.solubleFive (ι ∘ x) := by
  obtain ⟨G,H,hg,hh,hp,hb,hd⟩ := h
  obtain ⟨y,he,hy⟩ := node_lift_change v x G H hg hh
  rw [←he] at hp hb hd
  have hJ : (pfJacobian y ![1,3,4]).map φ = pfJacobian (φ ∘ y) ![1,3,4] := by
    ext i j
    simp only [Matrix.map_apply,pfJacobian,of_apply,←pfaffianDerivativeCoefficient_map]
    rfl
  have hD := node_residue_unit v (pfJacobian y ![1,3,4]).det (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hJ]
    exact hd)
  have hA := node_residue_unit v (pfaffianCoordinateMatrices y 0 0 1) (by
    rw [show φ (pfaffianCoordinateMatrices y 0 0 1) =
      pfaffianCoordinateMatrices (φ ∘ y) 0 0 1 from
      congrFun (congrFun (pfaffianCoordinateMatrices_map y φ 0).symm 0) 1]
    exact hp)
  apply hy
  refine pf_lift v y ![1,3,4] hD.1 ?_ hA.1 (by rw [hD.2,hA.2])
  intro i
  rw [hD.2,mul_zero,zero_add,localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,
    ←pfaffianOrderedCoefficient_map]
  exact hb i

theorem node_simple_soluble (x : Fin 50 → O) (h₂ : (2:k) ≠ 0)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) = 1) :
    HigherLocalModels.solubleFive (ι ∘ x) := by
  apply node_smooth_lift v
  apply node_smooth _ h₂ _ (node_simple_residue v x hn ho)
  rw [show φ ∘ x = fun i => φ (x i) from rfl,← pfaffianDiscriminant_map,
    IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one,localResidueIdeal_iff,ho]
  exact Or.inr le_rfl


def FiveUnitPoint (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v : FinitePrime K, v ∉ wildPlaces K → ∀ x : Fin 50 → LocalIntegers v,
    IsUnit (pfaffianDiscriminant x) →
      HigherLocalModels.solubleFive ((LocalIntegers v).subtype ∘ x)

theorem node_tame_two (hv : v ∉ wildPlaces K) : (2:k) ≠ 0 := by
  have h : (6:𝓞 K) ∉ v.asIdeal := by simpa using hv
  have h₂ : IsUnit (2:O) := by
    apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    change localValuation v ((LocalIntegers v).subtype 2) = 1
    rw [map_ofNat]
    exact (localTame_constants v h).1
  have he : IsUnit (2:k) := by rw [← map_ofNat φ 2]; exact h₂.map φ
  exact he.ne_zero

theorem five_local_point_of_unit (h : FiveUnitPoint K) : FiveLocalPoint K := by
  intro v hv x
  dsimp only
  intro hn ho
  have hd : pfaffianDiscriminant x ≠ 0 := by
    intro e
    apply hn
    rw [show (LocalIntegers v).subtype ∘ x = fun i => (LocalIntegers v).subtype (x i) from rfl,
      ←pfaffianDiscriminant_map,e,map_zero]
  rw [show (LocalIntegers v).subtype ∘ x = fun i => (LocalIntegers v).subtype (x i) from rfl,
    ←pfaffianDiscriminant_map] at ho
  change residueThreshold 1 ≤ localValuation v (↑(pfaffianDiscriminant x) : LocalField v) at ho
  rw [localNatOrder_val v _ hd,residueThreshold,residueThreshold,WithZero.exp_le_exp] at ho
  by_cases hz : localNatOrder v (pfaffianDiscriminant x) = 0
  · apply h v hv x
    rw [← IsLocalRing.notMem_maximalIdeal,←localResidueIdeal_one,localResidueIdeal_iff]
    simp [hd,hz]
  · exact node_simple_soluble v x (node_tame_two v hv) hd (by omega)

end SelmerRank.HigherRecord
