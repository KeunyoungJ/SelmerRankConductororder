import SelmerRank.ConicPolarMatrix

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]

def upperNilpotent (s : F) : Matrix (Fin 2) (Fin 2) F := !![0,s;0,0]
def lowerNilpotent : Matrix (Fin 2) (Fin 2) F := !![0,0;1,0]

theorem traceZero_square (x : Fin 3→F) :
    traceZeroMatrix x * traceZeroMatrix x = traceZeroQ x • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix,traceZeroQ,Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring

theorem traceZero_anticommutator (x y : Fin 3→F) :
    traceZeroMatrix x * traceZeroMatrix y + traceZeroMatrix y * traceZeroMatrix x =
      traceZeroPolar x y • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceZeroMatrix,traceZeroPolar] <;> ring

/-- Two nilpotents with nonzero polar pairing determine a common
projective conjugating frame. -/
theorem traceZero_simultaneous (x y : Fin 3→F) (hx : traceZeroQ x=0) (hy : traceZeroQ y=0)
    (hs : traceZeroPolar x y≠0) :
    ∃ g : PGL(Fin 2,F), projectiveAdjoint g (upperNilpotent (traceZeroPolar x y))=traceZeroMatrix x ∧
      projectiveAdjoint g lowerNilpotent=traceZeroMatrix y := by
  let X := traceZeroMatrix x
  let Y := traceZeroMatrix y
  let s := traceZeroPolar x y
  have hX : X*X=0 := by rw [traceZero_square,hx,zero_smul]
  have hY : Y*Y=0 := by rw [traceZero_square,hy,zero_smul]
  have hXY : X*Y+Y*X=s • 1 := traceZero_anticommutator x y
  have hn : X≠0 := by
    intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) F=>M 0 0) hXY
    rw [h,zero_mul,mul_zero,add_zero] at he
    exact hs (by simpa using he.symm)
  have hv : ∃ v : Fin 2→F,X *ᵥ v≠0 := by
    by_contra! h
    apply hn
    apply Matrix.ext
    intro i j
    have he := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,Finset.sum_ite_eq'] using he
  obtain ⟨v,hv⟩ := hv
  let u := X *ᵥ v
  let w := Y *ᵥ u
  have hu : X *ᵥ u=0 := by
    change X *ᵥ (X *ᵥ v)=0
    rw [Matrix.mulVec_mulVec,hX,zero_mulVec]
  have hw : Y *ᵥ w=0 := by
    change Y *ᵥ (Y *ᵥ u)=0
    rw [Matrix.mulVec_mulVec,hY,zero_mulVec]
  have hxu : X *ᵥ w=s • u := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F=>M *ᵥ u) hXY
    rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hu,mulVec_zero,
      add_zero,Matrix.smul_mulVec,one_mulVec] at h
    exact h
  let A : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j=>if j=0 then u i else w i
  have hAv (z : Fin 2→F) : A *ᵥ z=z 0 • u+z 1 • w := by
    funext i
    simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]
  have hd : A.det≠0 := by
    intro he
    obtain ⟨z,hz,hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    rw [hAv] at hAz
    have h := congrArg (fun t : Fin 2→F=>X *ᵥ t) hAz
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hu,hxu,smul_zero,
      zero_add,mulVec_zero,smul_smul] at h
    have hz1 : z 1=0 := (mul_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv)).resolve_right hs
    rw [hz1,zero_smul,add_zero] at hAz
    have hz0 := (smul_eq_zero.mp hAz).resolve_right hv
    apply hz
    funext i
    fin_cases i <;> assumption
  have hA : X*A=A*upperNilpotent s := by
    ext i j
    fin_cases j
    · have h := congrFun hu i
      simpa [A,upperNilpotent,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h
    · have h := congrFun hxu i
      simpa [A,upperNilpotent,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using h
  have hB : Y*A=A*lowerNilpotent := by
    ext i j
    fin_cases j
    · simp [A,lowerNilpotent,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,w]
    · have h := congrFun hw i
      simpa [A,lowerNilpotent,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h
  let g := GeneralLinearGroup.mkOfDetNeZero A hd
  refine ⟨ProjGenLinGroup.mk g,?_,?_⟩
  · rw [projectiveAdjoint_mk,glAdjoint]
    change A*upperNilpotent s*(g⁻¹).val=X
    rw [←hA,Matrix.mul_assoc,show A*(g⁻¹).val=1 from Units.mul_inv g,mul_one]
  · rw [projectiveAdjoint_mk,glAdjoint]
    change A*lowerNilpotent*(g⁻¹).val=Y
    rw [←hB,Matrix.mul_assoc,show A*(g⁻¹).val=1 from Units.mul_inv g,mul_one]

theorem projectiveAdjoint_twoNilpotents (g : PGL(Fin 2,F)) (s : F) (hs : s≠0)
    (h1 : projectiveAdjoint g (upperNilpotent s)=upperNilpotent s)
    (h2 : projectiveAdjoint g (lowerNilpotent (F:=F))=lowerNilpotent) : g=1 := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [projectiveAdjoint_mk,glAdjoint] at h1 h2
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F=>M*g.val) h1
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) F=>M*g.val) h2
  rw [Matrix.mul_assoc _ (g⁻¹).val,Units.inv_mul,mul_one] at h₁ h₂
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F=>M 0 0) h₁
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F=>M 0 0) h₂
  have hdiag := congrArg (fun M : Matrix (Fin 2) (Fin 2) F=>M 0 1) h₁
  simp [upperNilpotent,Matrix.mul_apply,Fin.sum_univ_two] at h10 hdiag
  simp [lowerNilpotent,Matrix.mul_apply,Fin.sum_univ_two] at h01
  have h10' : g 1 0=0 := h10.resolve_left hs
  have hdiag' : g 0 0=g 1 1 := mul_right_cancel₀ hs (by simpa [mul_comm] using hdiag)
  have hg0 : g 0 0≠0 := by
    intro he
    exact g.det_ne_zero (by rw [Matrix.det_fin_two]; simp [he,h10'])
  let u := Units.mk0 (g 0 0) hg0
  have he : g=GeneralLinearGroup.scalar (Fin 2) u := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,u,h10',h01,hdiag']
  rw [he,ProjGenLinGroup.mk_scalar]

end SelmerRank
