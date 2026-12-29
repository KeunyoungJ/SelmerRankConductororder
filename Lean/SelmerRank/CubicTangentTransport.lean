import SelmerRank.CubicInvariantTangent
import SelmerRank.SLAdjointDeterminant

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

def cubicActionPolynomial (a : Fin 10→R) (i : Fin 10) : MvPolynomial (Fin 3×Fin 3) R :=
  (cubicActionMatrix (fun j l=>X (j,l)) *ᵥ (fun j=>C (a j))) i

theorem cubicActionPolynomial_eval₂ (φ : R→+*S) (g : Matrix (Fin 3) (Fin 3) S)
    (a : Fin 10→R) (i : Fin 10) :
    eval₂ φ (fun p=>g p.1 p.2) (cubicActionPolynomial a i)=
      (cubicActionMatrix g *ᵥ (fun j=>φ (a j))) i := by
  let ψ := eval₂Hom φ (fun p : Fin 3×Fin 3=>g p.1 p.2)
  let Z : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3×Fin 3) R) := fun j l=>X (j,l)
  change ψ ((cubicActionMatrix Z *ᵥ (fun j=>C (a j))) i)=_
  rw [ψ.map_mulVec,cubicActionMatrix_map]
  have hm : Z.map ψ=g := by
    ext j l
    exact eval₂Hom_X' _ _ _
  have hc : ψ ∘ (fun j=>C (a j))=fun j=>φ (a j) := funext fun j=>eval₂Hom_C _ _ _
  rw [hm,hc]

/-- Actual directional derivative of the cubic substitution
representation with respect to its matrix coordinates. -/
def cubicTangentVector (a : Fin 10→R) (M : Matrix (Fin 3) (Fin 3) R) : Fin 10→R :=
  fun i=>∑ p : Fin 3×Fin 3,eval (fun p=>(1:Matrix (Fin 3) (Fin 3) R) p.1 p.2)
    (pderiv p (cubicActionPolynomial a i))*M p.1 p.2

theorem cubicTangentVector_sum {ι : Type} [Fintype ι] (a : Fin 10→R)
    (M : ι→Matrix (Fin 3) (Fin 3) R) (c : ι→R) :
    cubicTangentVector a (∑ j,c j • M j)=∑ j,c j • cubicTangentVector a (M j) := by
  funext i
  simp only [cubicTangentVector,Matrix.sum_apply,Matrix.smul_apply,Finset.mul_sum,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem dualCubicMatrix_vector (M : Matrix (Fin 3) (Fin 3) R) :
    (fun p : Fin 3×Fin 3=>dualCubicMatrix M p.1 p.2)=
      dualVector (fun p=>(1:Matrix (Fin 3) (Fin 3) R) p.1 p.2) (fun p=>M p.1 p.2) := by
  funext p
  apply TrivSqZeroExt.ext
  · exact (dualCubicMatrix_components M p.1 p.2).1
  · exact (dualCubicMatrix_components M p.1 p.2).2

theorem cubicTangentVector_dual (a : Fin 10→R) (M : Matrix (Fin 3) (Fin 3) R) :
    cubicActionMatrix (dualCubicMatrix M) *ᵥ (fun j=>inlHom R R (a j))=
      dualVector a (cubicTangentVector a M) := by
  funext i
  rw [←cubicActionPolynomial_eval₂,dualCubicMatrix_vector]
  apply TrivSqZeroExt.ext
  · rw [eval_dualVector_fst]
    have h := cubicActionPolynomial_eval₂ (RingHom.id R) (1:Matrix (Fin 3) (Fin 3) R) a i
    rw [eval₂_id,cubicActionMatrix_one,one_mulVec] at h
    exact h
  · exact eval_dualVector_snd _ _ _

theorem cubicTangentMatrix_column {k : Type} [Field k] (a : Fin 10→k) (j : SLChartIndex 2) :
    (fun i=>cubicTangentMatrix a i (cubicChartIndex j))=cubicTangentVector a (slChartTangent j) := by
  have he := cubicSLChart_dual_eval a (cubicChartIndex j)
  rw [cubicSLChart_action_matrix] at he
  simp only [Equiv.apply_eq_iff_eq] at he
  rw [slChart_at_vector _ (Finset.nodup_toList _) j (Finset.mem_toList.mpr (Finset.mem_univ _)),
    ←slChartTangent_map' (inlHom k k)] at he
  change cubicActionMatrix (dualCubicMatrix (slChartTangent j)) *ᵥ
    (fun i=>inlHom k k (a i))=dualVector a (fun i=>cubicTangentMatrix a i (cubicChartIndex j)) at he
  rw [cubicTangentVector_dual] at he
  funext i
  exact congrArg TrivSqZeroExt.snd (congrFun he i).symm

theorem cubicTangentVector_transport (a : Fin 10→R) (g M M' : Matrix (Fin 3) (Fin 3) R)
    (hg : g*M=M'*g) :
    cubicTangentVector (cubicActionMatrix g *ᵥ a) M =
      cubicActionMatrix g *ᵥ cubicTangentVector a M' := by
  let φ := inlHom R R
  let L := cubicActionMatrix g
  have hgm : g.map φ * (dualCubicMatrix M)=dualCubicMatrix M' * g.map φ := by
    change g.map φ*(1+(inr (1:R):TrivSqZeroExt R R) • M.map φ)=
      (1+(inr (1:R):TrivSqZeroExt R R) • M'.map φ)*g.map φ
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
    rw [Matrix.mul_smul (g.map φ) (inr (1:R):TrivSqZeroExt R R) (M.map φ),
      Matrix.smul_mul (inr (1:R):TrivSqZeroExt R R) (M'.map φ) (g.map φ)]
    have hmap := congrArg (Matrix.map · φ) hg
    rw [Matrix.map_mul,Matrix.map_mul] at hmap
    exact congrArg (fun Q=>g.map φ+(inr (1:R) : TrivSqZeroExt R R) • Q) hmap
  have he : cubicActionMatrix (dualCubicMatrix M)*L.map φ=
      L.map φ*cubicActionMatrix (dualCubicMatrix M') := by
    rw [show L.map φ=cubicActionMatrix (g.map φ) from cubicActionMatrix_map φ g,
      cubicActionMatrix_mul,cubicActionMatrix_mul,hgm]
  have hvec := congrArg (· *ᵥ (fun i=>φ (a i))) he
  rw [←mulVec_mulVec,←mulVec_mulVec] at hvec
  have hbase : L.map φ *ᵥ (fun i=>φ (a i))=fun i=>φ ((L *ᵥ a) i) := by
    funext i
    exact (φ.map_mulVec L a i).symm
  rw [hbase,cubicTangentVector_dual,cubicTangentVector_dual,inlMatrix_mulVec_dual] at hvec
  funext i
  exact congrArg TrivSqZeroExt.snd (congrFun hvec i)

variable {k : Type} [Field k]

def cubicAdjointMatrix (g g' : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 8) (Fin 8) k :=
  (slAdjointMatrix (s:=2) (by decide) g g').submatrix cubicChartIndex.symm cubicChartIndex.symm

theorem cubicAdjointMatrix_det (g g' : Matrix (Fin 3) (Fin 3) k)
    (hgg : g'*g=1) (hg : g.det=1) (hg' : g'.det=1) :
    (cubicAdjointMatrix g g').det=1 := by
  unfold cubicAdjointMatrix
  rw [det_submatrix_equiv_self,slAdjointMatrix_det _ _ _ hgg hg hg']

theorem cubicTangentMatrix_transport (a : Fin 10→k) (g g' : Matrix (Fin 3) (Fin 3) k)
    (hgg : g'*g=1) :
    cubicTangentMatrix (cubicActionMatrix g *ᵥ a)=
      cubicActionMatrix g*cubicTangentMatrix a*cubicAdjointMatrix g g' := by
  let L := cubicActionMatrix g
  let A := cubicTangentMatrix a
  let G := cubicAdjointMatrix g g'
  have hs (j : SLChartIndex 2) : (fun i=>(A*G) i (cubicChartIndex j))=
      cubicTangentVector a (g*slChartTangent j*g') := by
    funext i
    change (∑ l,A i l*G l (cubicChartIndex j))=_
    rw [←Equiv.sum_comp cubicChartIndex]
    have he (l : SLChartIndex 2) : G (cubicChartIndex l) (cubicChartIndex j)=
        slAdjointMatrix (s:=2) (by decide) g g' l j := by simp [G,cubicAdjointMatrix]
    simp_rw [he]
    change (∑ l,cubicTangentMatrix a i (cubicChartIndex l)*slAdjointMatrix (s:=2) (by decide) g g' l j)=_
    simp_rw [show ∀ l,cubicTangentMatrix a i (cubicChartIndex l)=cubicTangentVector a (slChartTangent l) i
      from fun l=>congrFun (cubicTangentMatrix_column a l) i]
    rw [←slAdjointMatrix_expansion (s:=2) (by decide) g g' hgg j,cubicTangentVector_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  apply Matrix.ext
  intro i l
  let j := cubicChartIndex.symm l
  rw [←show cubicChartIndex j=l from cubicChartIndex.apply_symm_apply l,Matrix.mul_assoc]
  have he := congrFun (cubicTangentVector_transport a g (slChartTangent j) (g*slChartTangent j*g')
    (by rw [Matrix.mul_assoc (g*slChartTangent j) g' g,hgg,Matrix.mul_one])) i
  rw [←cubicTangentMatrix_column] at he
  change cubicTangentMatrix (L *ᵥ a) i (cubicChartIndex j)=
    (L *ᵥ cubicTangentVector a (g*slChartTangent j*g')) i at he
  change cubicTangentMatrix (L *ᵥ a) i (cubicChartIndex j)=(L*(A*G)) i (cubicChartIndex j)
  rw [he,←hs]
  rfl

end SelmerRank
