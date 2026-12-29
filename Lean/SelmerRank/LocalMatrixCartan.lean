import SelmerRank.LocalMatrixGL

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localUniformizerPow_add (k l : ℕ) :
    localUniformizerPow v (k+l)=localUniformizerPow v k*localUniformizerPow v l := by
  simp only [localUniformizerPow,Nat.cast_add,zpow_add,map_mul,Units.val_mul]

theorem localUniformizerPow_zero : localUniformizerPow v 0=1 := by
  simp [localUniformizerPow]

def localCartanDiagonal {n : ℕ} (k : Fin n→ℕ) : Matrix (Fin n) (Fin n) (LocalField v) :=
  Matrix.diagonal fun i=>localUniformizerPow v (k i)

/-- A scalar times an integral matrix has the same projective class.
Smith decomposition and absorption of diagonal units give Cartan
decomposition in all dimensions. -/
theorem localMatrix_cartan_unsorted {n : ℕ} (g : Matrix (Fin (n+1)) (Fin (n+1)) (LocalField v))
    (hg : g.det≠0) :
    ∃ z : LocalField v,z≠0 ∧ ∃ k : Fin (n+1)→ℕ,
      ∃ U V : Matrix (Fin (n+1)) (Fin (n+1)) (LocalField v),
        localGL v U ∧ localGL v V ∧ g=z • (U*localCartanDiagonal v k*V) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1)×Fin (n+1)))
    (fun ij=>localValuation v (g ij.1 ij.2)) Finset.univ_nonempty
  let z := g p.1 p.2
  have hmax (i j : Fin (n+1)) : localValuation v (g i j)≤localValuation v z :=
    hp (i,j) (Finset.mem_univ _)
  have hz : z≠0 := by
    intro hz
    have h : g=0 := by
      apply Matrix.ext
      intro i j
      have hh := hmax i j
      rw [hz,map_zero,nonpos_iff_eq_zero] at hh
      exact (localValuation v).zero_iff.mp hh
    exact hg (by rw [h,Matrix.det_zero])
  let M : Matrix (Fin (n+1)) (Fin (n+1)) (LocalIntegers v) := fun i j=>
    ⟨g i j/z,by change localValuation v (g i j/z)≤1; rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr hz)]; exact hmax i j⟩
  let φ := (LocalIntegers v).subtype
  have hM : g=z • M.map φ := by
    apply Matrix.ext
    intro i j
    change g i j=z*(g i j/z)
    field_simp
  have hdet : M.det≠0 := by
    intro h
    apply hg
    rw [hM,Matrix.det_smul]
    change z^Fintype.card (Fin (n+1))*(φ.mapMatrix M).det=0
    rw [← φ.map_det,h,map_zero,mul_zero]
  obtain ⟨U,V,hU,hV,a,ha,h⟩ := matrix_PID_diagonal M hdet
  let k := fun i=>localNatOrder v (a i)
  let c := fun i=>(a i:LocalField v)/localUniformizerPow v (k i)
  have hc (i : Fin (n+1)) : localValuation v (c i)=1 := by
    dsimp only [c]
    rw [map_div₀,localUniformizerPow_value,show localValuation v (a i:LocalField v)=residueThreshold (k i)
      from localNatOrder_val v (a i) (ha i),div_self WithZero.exp_ne_zero]
  have hdiag : (Matrix.diagonal a).map φ=Matrix.diagonal c*localCartanDiagonal v k := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j
      rw [Matrix.map_apply,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,localCartanDiagonal,Matrix.diagonal_apply_eq]
      change (a i:LocalField v)=c i*localUniformizerPow v (k i)
      dsimp [c]
      exact (div_mul_cancel₀ _ (localUniformizerPow_nonzero v (k i))).symm
    · simp [hij,localCartanDiagonal]
  refine ⟨z,hz,k,U.map φ*Matrix.diagonal c,V.map φ,
    localGL_mul v (localGL_of_integral v U hU) (localGL_diagonal v c hc),localGL_of_integral v V hV,?_⟩
  rw [hM,h,Matrix.map_mul,Matrix.map_mul,hdiag]
  simp only [Matrix.mul_assoc]

theorem localCartanDiagonal_permute {n : ℕ} (k : Fin n→ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix (LocalField v)*localCartanDiagonal v k=
      localCartanDiagonal v (k∘σ)*σ.permMatrix (LocalField v) := by
  apply Matrix.ext
  intro i j
  rw [localCartanDiagonal,Matrix.mul_diagonal,localCartanDiagonal,Matrix.diagonal_mul]
  by_cases h : σ i=j
  · simp [Equiv.Perm.permMatrix,h,Function.comp_apply]
  · simp [Equiv.Perm.permMatrix,h]

/-- Sorted, centrally normalized Cartan decomposition: k(0)=0. The
same statement applies to every GL factor of the four representations. -/
theorem localMatrix_cartan {n : ℕ} (g : Matrix (Fin (n+1)) (Fin (n+1)) (LocalField v)) (hg : g.det≠0) :
    ∃ z : LocalField v,z≠0 ∧ ∃ k : Fin (n+1)→ℕ,Monotone k ∧ k 0=0 ∧
      ∃ U V : Matrix (Fin (n+1)) (Fin (n+1)) (LocalField v),
        localGL v U ∧ localGL v V ∧ g=z • (U*localCartanDiagonal v k*V) := by
  obtain ⟨z,hz,k,U,V,hU,hV,h⟩ := localMatrix_cartan_unsorted v g hg
  let σ := Tuple.sort k
  let P := σ.permMatrix (LocalField v)
  let Q := (σ⁻¹).permMatrix (LocalField v)
  have hP := localGL_permutation v σ
  have hQ := localGL_permutation v σ⁻¹
  have hQP : Q*P=1 := by
    change (σ⁻¹).permMatrix (LocalField v)*σ.permMatrix (LocalField v)=1
    rw [← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]
  have hsort : localCartanDiagonal v k=Q*localCartanDiagonal v (k∘σ)*P := by
    rw [Matrix.mul_assoc,← localCartanDiagonal_permute,← Matrix.mul_assoc,hQP,Matrix.one_mul]
  let a := (k∘σ) 0
  let l := fun i=>(k∘σ) i-a
  have hm : Monotone (k∘σ) := Tuple.monotone_sort k
  have hl : Monotone l := fun i j hij=>Nat.sub_le_sub_right (hm hij) _
  have hdiag : localCartanDiagonal v (k∘σ)=localUniformizerPow v a • localCartanDiagonal v l := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j
      rw [localCartanDiagonal,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,localCartanDiagonal,Matrix.diagonal_apply_eq]
      rw [← localUniformizerPow_add,Nat.add_sub_of_le (hm (Fin.zero_le i))]
    · simp [localCartanDiagonal,hij]
  refine ⟨z*localUniformizerPow v a,mul_ne_zero hz (localUniformizerPow_nonzero v a),l,hl,by simp [l,a],
    U*Q,P*V,localGL_mul v hU hQ,localGL_mul v hP hV,?_⟩
  rw [h,hsort,hdiag,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  simp only [Matrix.mul_assoc]

end SelmerRank
