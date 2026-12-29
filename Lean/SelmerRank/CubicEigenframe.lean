import SelmerRank.CubicAdjointDescent
import SelmerRank.CubicProjectiveDescent
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Eigenvectors, spectral projections, and the degree-three permutation
action attached to a fixed regular semisimple matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section

open Matrix Filter Module
open scoped Classical MatrixGroups Topology NumberField

namespace SelmerRank.CubicEigenframe
open CubicAdjointDescent CubicProjectiveDescent
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => GaloisAut K
local notation "G" => PGL(Fin 3,Ω)
local notation "D" => GL (Fin 3) Ω

structure Frame (a : Γ → G) (X : Mat Ω) (p : Polynomial K) where
  fixed : Fixed a X
  monic : p.Monic
  degree : p.natDegree = 3
  charpoly : p.map (algebraMap K Ω) = X.charpoly
  root : Fin 3 → Ω
  inj : Function.Injective root
  isRoot : ∀ i, X.charpoly.IsRoot (root i)
  U : D
  diag : X * U.val = U.val * Matrix.diagonal root
  ρ : Γ →* Equiv.Perm (Fin 3)
  perm : ∀ σ i, σ (root i) = root (ρ σ i)

theorem exhaustive {F : Type} [Field F] (p : Polynomial F) (hd : p.natDegree = 3)
    (x : Fin 3 → F) (hi : Function.Injective x) (hx : ∀ i, p.IsRoot (x i))
    {y : F} (hy : p.IsRoot y) : ∃ i, x i = y := by
  have hn : p ≠ 0 := by rintro rfl; simp at hd
  have hle : Finset.univ.image x ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hx i))
  have he : Finset.univ.image x = p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hle
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin,←hd]
    exact p.roots.toFinset_card_le.trans (Polynomial.card_roots' p)
  have hmem := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hy)
  rw [←he] at hmem
  simpa using hmem

theorem permutation {p : Polynomial K} (hd : p.natDegree = 3)
    (x : Fin 3 → Ω) (hi : Function.Injective x)
    (hx : ∀ i, (p.map (algebraMap K Ω)).IsRoot (x i)) :
    ∃ ρ : Γ →* Equiv.Perm (Fin 3), ∀ σ i, σ (x i) = x (ρ σ i) := by
  have he (σ : Γ) (i : Fin 3) : ∃ j, x j = σ (x i) := by
    have hd' := (Polynomial.natDegree_map_eq_of_injective (algebraMap K Ω).injective p).trans hd
    apply exhaustive _ hd' x hi hx
    have h := (hx i).map σ.toRingHom
    have hσ : σ.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω := RingHom.ext fun r => σ.commutes r
    rw [Polynomial.map_map,hσ] at h
    exact h
  choose f hf using he
  have hinj (σ : Γ) : Function.Injective (f σ) := by
    intro i j h
    apply hi
    apply σ.injective
    rw [←hf,←hf,h]
  let r (σ : Γ) := Equiv.ofBijective (f σ) (⟨hinj σ,Finite.injective_iff_surjective.mp (hinj σ)⟩)
  refine ⟨{ toFun := r, map_one' := ?_, map_mul' := ?_ },fun σ i => (hf σ i).symm⟩
  · exact Equiv.ext fun i => hi (hf 1 i)
  · intro σ τ
    apply Equiv.ext
    intro i
    apply hi
    change x (f (σ*τ) i) = x (f σ (f τ i))
    rw [hf,hf,hf,AlgEquiv.mul_apply]

theorem diagonalize {F : Type} [Field F] (X : Mat F)
    (x : Fin 3 → F) (hi : Function.Injective x) (hx : ∀ i, X.charpoly.IsRoot (x i)) :
    ∃ U : GL (Fin 3) F, X * U.val = U.val * Matrix.diagonal x := by
  have he (i : Fin 3) : Module.End.HasEigenvalue (Matrix.toLin' X) (x i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    exact hx i
  choose v hv using fun i => (he i).exists_hasEigenvector
  have hl := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' X) x hi v hv
  let U : Mat F := Matrix.of fun i j => v j i
  have hd : U.det ≠ 0 := by
    intro hz
    obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hsum : ∑ j, c j • v j = 0 := by
      funext i
      simpa [U,Matrix.mulVec,dotProduct,mul_comm] using congrFun he i
    exact hc (funext (Fintype.linearIndependent_iff.mp hl _ hsum))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero U hd,?_⟩
  change X * U = U * Matrix.diagonal x
  ext i j
  rw [Matrix.mul_diagonal,mul_comm (U i j)]
  exact congrFun (hv j).apply_eq_smul i

variable {a : GaloisAut K → PGL(Fin 3,AlgebraicClosure K)} {X : Mat (AlgebraicClosure K)} {p : Polynomial K}

theorem exists_frame (hX : Fixed a X) (hp : p.Monic) (hd : p.natDegree = 3)
    (he : p.map (algebraMap K Ω) = X.charpoly)
    (x : Fin 3 → Ω) (hi : Function.Injective x) (hx : ∀ i, X.charpoly.IsRoot (x i)) :
    Nonempty (Frame a X p) := by
  obtain ⟨U,hU⟩ := diagonalize X x hi hx
  obtain ⟨ρ,hρ⟩ := permutation hd x hi (fun j => by rw [he]; exact hx j)
  exact ⟨⟨hX,hp,hd,he,x,hi,hx,U,hU,ρ,hρ⟩⟩

namespace Frame
variable (F : Frame a X p)

theorem ρ_lc : IsLocallyConstant F.ρ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ i, τ (F.root i) = σ (F.root i) :=
    Filter.eventually_all.mpr fun i => (galoisEval_locallyConstant _).eventually_eq σ
  filter_upwards [h] with τ hτ
  exact Equiv.ext fun i => F.inj ((F.perm τ i).symm.trans ((hτ i).trans (F.perm σ i)))

def E (i : Fin 3) : Mat Ω := conjMat F.U (Matrix.single i i 1)

theorem E_sum : ∑ i, F.E i = 1 := by
  have he : (∑ i : Fin 3, Matrix.single i i (1:Ω)) = (1:Mat Ω) := by
    rw [Matrix.sum_single_eq_diagonal]
    exact Matrix.diagonal_one
  unfold E conjMat
  rw [←Finset.sum_mul,←Finset.mul_sum,he,mul_one,Units.mul_inv]

theorem E_mul (i j : Fin 3) : F.E i * F.E j = if i = j then F.E i else 0 := by
  unfold E
  rw [←adj_mk,←adj_mk,←adj_prod]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,Matrix.single_mul_single_same,one_mul]
  · rw [ite_eq_right h,Matrix.single_mul_single_of_ne _ _ _ _ h,adj_zero]

theorem E_ne_zero (i : Fin 3) : F.E i ≠ 0 := by
  unfold E
  rw [←adj_mk]
  intro h
  have he := adj_injective _ (h.trans (adj_zero _).symm)
  exact (show (1:Ω) ≠ 0 from one_ne_zero) (by simpa using congrArg (fun A : Mat Ω => A i i) he)

/-- The twisted Galois representative in the eigenbasis is monomial. -/
def twist (σ : Γ) (B : D) : D :=
  F.U⁻¹ * (B * GeneralLinearGroup.map σ.toRingHom F.U)

theorem twist_eq (σ : Γ) (B : D) :
    F.U * F.twist σ B = B * GeneralLinearGroup.map σ.toRingHom F.U :=
  mul_inv_cancel_left _ _

theorem twist_diag (σ : Γ) (B : D) (hB : ProjGenLinGroup.mk B = a σ) :
    Matrix.diagonal F.root * (F.twist σ B).val =
      (F.twist σ B).val * Matrix.diagonal (fun i => F.root (F.ρ σ i)) := by
  have hσ := F.fixed σ
  rw [←hB,adj_mk,conjMat] at hσ
  have he : X * B.val = B.val * X.map σ.toRingHom := by
    exact (congrArg (fun Z => Z * B.val) hσ.symm).trans (Units.inv_mul_cancel_right _ B)
  have hd := congrArg (fun Y : Mat Ω => Y.map σ.toRingHom) F.diag
  have hp : (Matrix.diagonal F.root).map σ.toRingHom =
      Matrix.diagonal (fun i => F.root (F.ρ σ i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      exact (by simpa using F.perm σ i)
    · simp [h]
  rw [Matrix.map_mul,Matrix.map_mul,hp] at hd
  have hh := congrArg Units.val (F.twist_eq σ B)
  change F.U.val * (F.twist σ B).val = B.val * F.U.val.map σ.toRingHom at hh

  apply (show Function.Injective (fun Z : Mat Ω => F.U.val * Z) from
    Function.LeftInverse.injective (g:=fun Z => (F.U⁻¹).val * Z) (Units.inv_mul_cancel_left _))
  dsimp only
  rw [←mul_assoc,←F.diag,mul_assoc,hh,←mul_assoc,he,mul_assoc,hd,←mul_assoc,←hh,mul_assoc]

theorem twist_zero (σ : Γ) (B : D) (hB : ProjGenLinGroup.mk B = a σ)
    (i j : Fin 3) (h : i ≠ F.ρ σ j) : (F.twist σ B).val i j = 0 := by
  have he := congrArg (fun Z : Mat Ω => Z i j) (F.twist_diag σ B hB)
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (F.root i)] at he
  by_contra hn
  exact h (F.inj (mul_left_cancel₀ hn he))

theorem twist_single (σ : Γ) (B : D) (hB : ProjGenLinGroup.mk B = a σ) (i : Fin 3) :
    (F.twist σ B).val * Matrix.single i i 1 =
      Matrix.single (F.ρ σ i) (F.ρ σ i) 1 * (F.twist σ B).val := by
  ext j k
  by_cases hk : k = i
  · subst k
    rw [Matrix.mul_single_apply_same,mul_one]
    by_cases hj : j = F.ρ σ i
    · subst j
      rw [Matrix.single_mul_apply_same,one_mul]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hj,F.twist_zero σ B hB _ _ hj]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk]
    by_cases hj : j = F.ρ σ i
    · subst j
      rw [Matrix.single_mul_apply_same,one_mul,F.twist_zero σ B hB]
      exact fun he => hk ((F.ρ σ).injective he.symm)
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hj]

theorem E_perm (σ : Γ) (i : Fin 3) :
    adj (a σ) ((F.E i).map σ.toRingHom) = F.E (F.ρ σ i) := by
  obtain ⟨B,hB⟩ := ProjGenLinGroup.mk_surjective (a σ)
  unfold E
  rw [←adj_mk,adj_map,Matrix.map_single,map_one,ProjGenLinGroup.map_mk,
    ←hB,←adj_mul,←map_mul,←F.twist_eq,map_mul,adj_mul,adj_mk (F.twist σ B),
    conjMat,F.twist_single σ B hB,mul_assoc,Units.mul_inv,mul_one,adj_mk]

theorem twist_nonzero (σ : Γ) (B : D) (hB : ProjGenLinGroup.mk B = a σ)
    (i : Fin 3) : (F.twist σ B).val (F.ρ σ i) i ≠ 0 := by
  intro h
  apply (Matrix.linearIndependent_cols_of_det_ne_zero (F.twist σ B).det_ne_zero).ne_zero i
  funext j
  obtain rfl | hj := eq_or_ne j (F.ρ σ i)
  · exact h
  · exact F.twist_zero σ B hB j i hj

theorem column_action (σ : Γ) (B : D) (hB : ProjGenLinGroup.mk B = a σ) (i : Fin 3) :
    B.val *ᵥ (fun j => σ (F.U.val j i)) =
      (F.twist σ B).val (F.ρ σ i) i • F.U.val.col (F.ρ σ i) := by
  have hh := congrArg Units.val (F.twist_eq σ B)
  change F.U.val * (F.twist σ B).val = B.val * F.U.val.map σ.toRingHom at hh
  funext j
  change (B.val * F.U.val.map σ.toRingHom) j i = _
  rw [←hh,Matrix.mul_apply,Finset.sum_eq_single (F.ρ σ i)]
  · exact mul_comm _ _
  · intro k _ hk
    rw [F.twist_zero σ B hB k i hk,mul_zero]
  · simp

theorem stable_of_fixed (i : Fin 3) (hi : ∀ σ, F.ρ σ i = i) : StableLine a := by
  refine ⟨F.U.val.col i,(Matrix.linearIndependent_cols_of_det_ne_zero F.U.det_ne_zero).ne_zero i,?_⟩
  intro σ
  obtain ⟨B,hB⟩ := ProjGenLinGroup.mk_surjective (a σ)
  refine ⟨B,hB,Units.mk0 _ (F.twist_nonzero σ B hB i),?_⟩
  exact (F.column_action σ B hB i).trans
    (congrArg (fun k => (F.twist σ B).val (F.ρ σ i) i • F.U.val.col k) (hi σ))

end Frame
end SelmerRank.CubicEigenframe
