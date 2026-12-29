import SelmerRank.CubicFiniteUpper

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

variable (v : FinitePrime K)
local notation "L" => LocalField v
local notation "M" => Matrix (Fin 3) (Fin 3) (LocalField v)

/-- A column permutation puts a nonzero entry of maximal absolute value last. -/
theorem cubicLastPivot (G : GL (Fin 3) L) :
    ∃ H : GL (Fin 3) L, localProjectiveMatrixRel v G.val H.val ∧
      H.val 2 2 ≠ 0 ∧ ∀ j, localValuation v (H.val 2 j) ≤ localValuation v (H.val 2 2) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => localValuation v (G.val 2 i)) Finset.univ_nonempty
  let σ := Equiv.swap 2 j
  let W := σ.permMatrix L
  have hw : localGL v W := localGL_permutation v σ
  let H := G * GeneralLinearGroup.mkOfDetNeZero W (localGL_det_ne_zero v hw)
  have he (i : Fin 3) : H.val 2 i = G.val 2 (σ i) := by
    change (G.val * W) 2 i = _
    rw [Matrix.mul_apply]
    simp [W, Equiv.Perm.permMatrix, ← Equiv.eq_symm_apply, σ]
  have hlast : H.val 2 2 = G.val 2 j := by rw [he]; simp [σ]
  refine ⟨H,⟨1,one_ne_zero,W,hw,(one_smul _ _).symm⟩,?_,?_⟩
  · rw [hlast]
    intro hz
    have hzero (i : Fin 3) : G.val 2 i = 0 := by
      have h := hj i (Finset.mem_univ _)
      rw [hz,map_zero] at h
      exact (localValuation v).map_eq_zero_iff.mp (le_antisymm h zero_le)
    exact G.det_ne_zero (by simp [Matrix.det_fin_three,hzero])
  · intro i
    rw [he,hlast]
    exact hj _ (Finset.mem_univ _)

theorem cubicClearLastRow (G : GL (Fin 3) L) (hz : G.val 2 2 ≠ 0)
    (h : ∀ j, localValuation v (G.val 2 j) ≤ localValuation v (G.val 2 2)) :
    ∃ H : GL (Fin 3) L, localProjectiveMatrixRel v G.val H.val ∧
      H.val 2 0 = 0 ∧ H.val 2 1 = 0 ∧ H.val 2 2 ≠ 0 := by
  let z := G.val 2 2
  let a (i : Fin 3) := -(G.val 2 i / z)
  let W : M := !![1,0,0;0,1,0;a 0,a 1,1]
  have ha (i : Fin 3) : localValuation v (a i) ≤ 1 := by
    rw [show a i = -(G.val 2 i / z) from rfl, (localValuation v).map_neg,map_div₀]
    exact (div_le_one₀ ((localValuation v).pos_iff.mpr hz)).mpr (h i)
  have hw : localGL v W := by
    refine ⟨?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [W,ha]
    · simp [W,Matrix.det_fin_three]
  let H := G * GeneralLinearGroup.mkOfDetNeZero W (localGL_det_ne_zero v hw)
  refine ⟨H,⟨1,one_ne_zero,W,hw,(one_smul _ _).symm⟩,?_⟩
  change (G.val*W) 2 0 = 0 ∧ (G.val*W) 2 1 = 0 ∧ (G.val*W) 2 2 ≠ 0
  simp [W,a,z,Matrix.mul_apply,Fin.sum_univ_three,hz,mul_div_cancel₀]

private theorem cubicBlockIdentity {F : Type} [Field F] (G : Matrix (Fin 3) (Fin 3) F)
    (h0 : G 2 0 = 0) (h1 : G 2 1 = 0) (hz : G 2 2 ≠ 0)
    (s : Fˣ) (b r : F) (hr : r ≠ 0) (w : Matrix (Fin 2) (Fin 2) F)
    (he : (quarticUpperGL s b).val = r • (!![G 0 0,G 0 1;G 1 0,G 1 1]*w)) :
    let z := G 2 2
    let t := Units.mk0 (r*z)⁻¹ (inv_ne_zero (mul_ne_zero hr hz))
    (cubicUpperGL (t*s) t (t.val*b) (z⁻¹*G 0 2) (z⁻¹*G 1 2)).val =
      z⁻¹ • (G * !![w 0 0,w 0 1,0;w 1 0,w 1 1,0;0,0,1]) := by
  let A : Matrix (Fin 2) (Fin 2) F := !![G 0 0,G 0 1;G 1 0,G 1 1]
  intro z t
  have hentry (i j : Fin 2) :
      (quarticUpperGL s b).val i j = r * (A*w) i j := congrFun (congrFun he i) j
  have e00 := hentry 0 0
  have e01 := hentry 0 1
  have e10 := hentry 1 0
  have e11 := hentry 1 1
  simp [quarticUpperGL,A,Matrix.mul_apply,Fin.sum_univ_two] at e00 e01 e10 e11
  have hscale (a b : F) (h : a = r*b) : (G 2 2)⁻¹*r⁻¹*a = (G 2 2)⁻¹*b := by
    rw [h, mul_assoc, inv_mul_cancel_left₀ hr]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [cubicUpperGL, t, z, Matrix.mul_apply, Fin.sum_univ_three,h0,h1,hz]
  · exact hscale _ _ e00
  · exact hscale _ _ e01
  · exact e10.resolve_left hr
  · exact inv_eq_of_mul_eq_one_right e11.symm

theorem cubicReduceBlock (G : GL (Fin 3) L) (h0 : G.val 2 0 = 0)
    (h1 : G.val 2 1 = 0) (hz : G.val 2 2 ≠ 0) :
    ∃ s t : Lˣ, ∃ b c d : L,
      localProjectiveMatrixRel v G.val (cubicUpperGL s t b c d).val := by
  let A : Matrix (Fin 2) (Fin 2) L := !![G.val 0 0,G.val 0 1;G.val 1 0,G.val 1 1]
  have hA : A.det ≠ 0 := by
    intro h
    apply G.det_ne_zero
    rw [Matrix.det_fin_three,h0,h1]
    simp [A,Matrix.det_fin_two] at h
    linear_combination G.val 2 2 * h
  obtain ⟨s,b,r,hr,w,hw,he⟩ := localQuarticUpper_matrix v (GeneralLinearGroup.mkOfDetNeZero A hA)
  let W : M := !![w 0 0,w 0 1,0;w 1 0,w 1 1,0;0,0,1]
  have hW : localGL v W := by
    refine ⟨?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [W,hw.1]
    · simpa [W,Matrix.det_fin_three,Matrix.det_fin_two] using hw.2
  let z := G.val 2 2
  let t := Units.mk0 (r*z)⁻¹ (inv_ne_zero (mul_ne_zero hr hz))
  refine ⟨t*s,t,t.val*b,z⁻¹*G.val 0 2,z⁻¹*G.val 1 2,z⁻¹,inv_ne_zero hz,W,hW,?_⟩
  exact cubicBlockIdentity G.val h0 h1 hz s b r hr w he

theorem localCubicUpper_matrix (G : GL (Fin 3) L) :
    ∃ s t : Lˣ, ∃ b c d : L, localProjectiveMatrixRel v G.val (cubicUpperGL s t b c d).val := by
  obtain ⟨H,hH,hz,hm⟩ := cubicLastPivot v G
  obtain ⟨B,hB,h0,h1,hz'⟩ := cubicClearLastRow v H hz hm
  obtain ⟨s,t,b,c,d,h⟩ := cubicReduceBlock v B h0 h1 hz'
  exact ⟨s,t,b,c,d,localProjectiveMatrixRel_trans v hH (localProjectiveMatrixRel_trans v hB h)⟩

theorem localCubicUpper_decomp (l : LocalCubicPGL v) :
    ∃ s t : Lˣ, ∃ b c d : L, ∃ u ∈ localCubicU v, l = u * cubicUpperPGL s t b c d ∧
      (l ∈ localCubicU v → s = 1 ∧ t = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  by_cases hl : l ∈ localCubicU v
  · exact ⟨1,1,0,0,0,l,hl,by rw [cubicUpperPGL_one,mul_one],fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective l.unop
  obtain ⟨s,t,b,c,d,h⟩ := localCubicUpper_matrix v G
  have hr := (localCubicU_rightRel v (cubicUpperGL s t b c d) G).mpr (localProjectiveMatrixRel_symm v h)
  rw [QuotientGroup.rightRel_apply,show op (ProjGenLinGroup.mk G) = l from unop_injective hG] at hr
  exact ⟨s,t,b,c,d,l*(cubicUpperPGL s t b c d)⁻¹,hr,by group,fun h => False.elim (hl h)⟩

end SelmerRank
