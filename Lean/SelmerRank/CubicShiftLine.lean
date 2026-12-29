import SelmerRank.CubicCoordinate
import SelmerRank.CubicBinaryDescent
import SelmerRank.CubicTameNorm

/-! A global norm trivializes the cyclic shift on the even subgroup.
Its fixed eigenspace supplies a projective point for descent. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix
open scoped Classical MatrixGroups SelmerRank.CubicPermutation
namespace SelmerRank.CubicShiftLine
open CubicPermutation CubicShift CubicEigenframe CubicAdjointDescent
open CubicProjectiveDescent CubicBinaryDescent
open CubicRational (gal)

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)
local notation "D" => GL (Fin 3) Ω
local notation "V" => Fin 3 → Ω

theorem binary (ρ : Γ →* S₃) (τ : Γ) (ht : τ ∉ H ρ) (σ : Γ) :
    (σ ∈ H ρ ∧ τ⁻¹*σ*τ ∈ H ρ) ∨ (σ*τ ∈ H ρ ∧ τ⁻¹*σ ∈ H ρ) := by
  let f := Equiv.Perm.sign.comp ρ
  change f τ ≠ 1 at ht
  change (f σ = 1 ∧ f (τ⁻¹*σ*τ) = 1) ∨ (f (σ*τ) = 1 ∧ f (τ⁻¹*σ) = 1)
  simp only [map_mul,map_inv]
  rcases Int.units_eq_one_or (f τ) with h|h
  · exact (ht h).elim
  rcases Int.units_eq_one_or (f σ) with g|g
  · left
    simp [g]
  · right
    rw [g,h]
    decide

theorem rot_pow (i j : Fin 3) : (rot ^ j.val) i = i+j := by
  fin_cases i <;> fin_cases j <;> rfl

variable {a : GaloisAut K → PGL(Fin 3, AlgebraicClosure K)} {X : Mat (AlgebraicClosure K)} {p : Polynomial K} (F : Frame a X p) (S : Shift F)

def normalized (z : V) : Mat Ω := ∑ j, z j • (S.Y * F.E j)

theorem normalized_fixed (hl : IsLocallyConstant a)
    (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ)) (z : V) (s : Γ) (hs : s ∈ H F.ρ)
    (hz : ∀ j, s (z j) = z (F.ρ s j)) :
    adj (a s) ((normalized F S z).map s.toRingHom) = normalized F S z := by
  unfold normalized
  change (adjAction a hl ha).act s (∑ j, z j • (S.Y * F.E j)) = _
  rw [(adjAction a hl ha).act_sum]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans
    (Equiv.sum_comp (F.ρ s) (fun j => z j • (S.Y * F.E j)))
  change adj (a s) ((z j • (S.Y * F.E j)).map s.toRingHom) = _
  rw [CubicAdjointDescent.map_smul, Matrix.map_mul]
  rw [adj_smul,adj_prod,S.fixed s hs,F.E_perm]
  exact congrArg (· • _) (hz j)

theorem normalized_matrix (z : V) :
    normalized F S z = conjMat F.U (weightedShift (fun j => z j * (S.w j : Ω))) := by
  have hy : S.Y = conjMat F.U (weightedShift fun j => (S.w j : Ω)) := by
    rw [weightedShift,←S.matrix]
    simp [conjMat, mul_assoc]
  rw [normalized,hy]
  change ∑ j, z j • (conjMat F.U _ * conjMat F.U _) = _
  have hc (B C : Mat Ω) : conjMat F.U B * conjMat F.U C = conjMat F.U (B*C) := by
    simp [conjMat,mul_assoc]
  simp_rw [hc,← adj_mk,← adj_smul]
  change ∑ j, adjLinear _ _ = adjLinear _ _
  rw [← map_sum]
  congr 1
  unfold weightedShift
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.single_mul_single_same,mul_one,Matrix.smul_single,smul_eq_mul]
  · intro j _ h
    rw [Matrix.single_mul_single_of_ne _ _ _ _ h]
  · simp

theorem line_of_shift [CharZero K] (hl : IsLocallyConstant a)
    (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ)) (z : V)
    (hz : ∀ s ∈ H F.ρ, ∀ j, s (z j) = z (F.ρ s j))
    (hp : ∏ j, z j * (S.w j : Ω) = 1) : Trivial a := by
  let w : V := fun j => z j * (S.w j : Ω)
  let T := normalized F S z
  obtain ⟨x,hx,hfix⟩ := CubicCoordinate.fixed_vector w hp
  let v := F.U.val *ᵥ x
  have inj (B : D) := (mulVec_injective_iff_isUnit (A:=B.val)).mpr ⟨B,rfl⟩
  have hv : v ≠ 0 := fun he => hx (inj F.U (he.trans (mulVec_zero _).symm))
  have hT (y : V) : T *ᵥ y = y ↔ weightedShift w *ᵥ ((F.U⁻¹).val *ᵥ y) =
      (F.U⁻¹).val *ᵥ y := by
    rw [show T = _ from normalized_matrix F S z,conjMat,←mulVec_mulVec,←mulVec_mulVec]
    exact ⟨fun h => by
      have he := congrArg ((F.U⁻¹).val *ᵥ ·) h
      rw [mulVec_mulVec,F.U.inv_mul,one_mulVec] at he
      exact he,fun h => by rw [h,mulVec_mulVec,F.U.mul_inv,one_mulVec]⟩
  have hvT : T *ᵥ v = v := by
    rw [hT,show v = F.U.val *ᵥ x from rfl,mulVec_mulVec _ (F.U⁻¹).val,F.U.inv_mul,one_mulVec]
    exact hfix
  apply from_subgroup a hl ha (H F.ρ) (binary F.ρ) v hv
  intro s hs
  obtain ⟨B,hB⟩ := ProjGenLinGroup.mk_surjective (a s)
  let y := B.val *ᵥ (fun i => s (v i))
  have hy : y ≠ 0 := by
    intro he
    have hh := inj B (he.trans (mulVec_zero _).symm)
    apply hv
    ext i
    exact s.injective ((congrFun hh i).trans (map_zero s).symm)
  have hyT : T *ᵥ y = y := by
    have hm := normalized_fixed F S hl ha z s hs (hz s hs)
    rw [← hB,adj_mk,conjMat] at hm
    change B.val * T.map s.toRingHom * (B⁻¹).val = T at hm
    have he : T.map s.toRingHom *ᵥ (fun i => s (v i)) = fun i => s (v i) := by
      ext i
      exact (s.toRingHom.map_mulVec T v i).symm.trans (congrArg s (congrFun hvT i))
    rw [←hm,show y = B.val *ᵥ (fun i => s (v i)) from rfl,←mulVec_mulVec,←mulVec_mulVec,
      mulVec_mulVec _ (B⁻¹).val,B.inv_mul,one_mulVec,he]
  obtain ⟨c,hc⟩ := CubicCoordinate.proportional w _ _ ((hT v).mp hvT)
    ((hT y).mp hyT) (fun he => hv (inj F.U⁻¹ (he.trans (mulVec_zero _).symm)))
  have he : y = c • v := by
    apply inj F.U⁻¹
    rw [mulVec_smul,hc]
  exact ⟨B,hB,Units.mk0 c (fun hn => hy (he.trans (by rw [hn,zero_smul]))),he⟩

theorem from_norm [NumberField K] [NumberField ↥(E F.ρ)] [NumberField ↥(L F.ρ)]
    [Normal K (L F.ρ)] [IsGalois ↥(E F.ρ) ↥(L F.ρ)] (hl : IsLocallyConstant a)
    (ha : ∀ σ τ, a (σ*τ) = a σ * gal σ (a τ)) (s : Γ) (hr : F.ρ s = rot)
    (b : (L F.ρ)ˣ) (hb : Algebra.norm ↥(E F.ρ) (b : L F.ρ) = (S.t : E F.ρ)) :
    Trivial a := by
  let σ := auto F.ρ s (H_rot F.ρ hr)
  let z : V := fun j => (((σ ^ j.val) (b : L F.ρ) : L F.ρ) : Ω)⁻¹
  apply line_of_shift F S hl ha z
  · intro t ht j
    obtain ⟨r,he,hm⟩ := restrict_eq_auto_pow F.ρ s (H_rot F.ρ hr) hr t ht
    rw [he,rot_pow]
    unfold z
    rw [map_inv₀,hm]
    congr 2
    change (σ ^ r.val) ((σ ^ j.val) _) = _
    rw [←AlgEquiv.mul_apply,← pow_add]
    have hc : σ ^ 3 = 1 := CubicTameNorm.sigma_three (degree_L F.ρ F.ρ_lc hr) σ
    fin_cases j <;> fin_cases r <;> simp [pow_succ,hc]
  · rw [Finset.prod_mul_distrib,S.prod]
    have hc := CubicTameNorm.cyclic_norm (degree_L F.ρ F.ρ_lc hr) σ
      (auto_ne_one F.ρ F.ρ_lc s _ hr) (b:L F.ρ)
    rw [hb] at hc
    have hd := congrArg (fun y : L F.ρ => (y:Ω)) hc
    change ((algebraMap ↥(E F.ρ) ↥(L F.ρ) S.t.val : L F.ρ) : Ω) = _ at hd
    rw [algebraMap_coe] at hd
    change (S.t.val:Ω) = (b.val:Ω) * (σ b.val:Ω) * (σ (σ b.val):Ω) at hd
    unfold z
    rw [Finset.prod_inv_distrib,Fin.prod_univ_three,hd]
    simp [pow_two,AlgEquiv.mul_apply]
    rw [← _root_.mul_inv_rev,← _root_.mul_inv_rev,←hd]
    exact inv_mul_cancel₀ ((map_ne_zero (E F.ρ).val).mpr S.t.ne_zero)

end SelmerRank.CubicShiftLine
