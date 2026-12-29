import SelmerRank.StandardTorusWeights

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank

variable {F : Type} [Field F] [Algebra ℝ F]

/-- The positive real split torus inside a real or complex
representation, via the specified algebra map. -/
def representationTorusEntry (scale n : ℕ) (x : ℕ → ℝ) (i : Fin n) : F :=
  algebraMap ℝ F (standardTorusEntry scale n x i)

theorem representationTorus_prod_one {scale n : ℕ} (hD : StandardTorusCompatible scale n)
    (x : ℕ → ℝ) : ∏ i : Fin n, representationTorusEntry (F:=F) scale n x i=1 := by
  unfold representationTorusEntry
  rw [← map_prod,← Matrix.det_diagonal,standardTorus_det_one hD,map_one]

theorem representationTorus_det_one {scale n : ℕ} (hD : StandardTorusCompatible scale n)
    (x : ℕ → ℝ) : (Matrix.diagonal (representationTorusEntry (F:=F) scale n x)).det=1 := by
  rw [Matrix.det_diagonal,representationTorus_prod_one hD]

/-- The cubic coefficient indexed by a nondecreasing triple, including
multiplicities when indices repeat. -/
def cubicMonomial (i j k : Fin 3) : Fin 3 →₀ ℕ :=
  Finsupp.single i 1+Finsupp.single j 1+Finsupp.single k 1

omit [Algebra ℝ F] in
theorem cubicMonomial_diagonal_factor (d : Fin 3 → F) (i j k : Fin 3) :
    (∏ l ∈ (cubicMonomial i j k).support,d l^((cubicMonomial i j k) l))=d i*d j*d k := by
  change (cubicMonomial i j k).prod (fun l n => d l^n)=_
  unfold cubicMonomial
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

/-- These are the actual ternary cubic weights used in cuspData3. -/
theorem cubicTorus_weight (f : TernaryCubic F) (x : ℕ → ℝ) (i j k : Fin 3) :
    (f.transform (Matrix.diagonal (representationTorusEntry 3 3 x))).val.coeff (cubicMonomial i j k) =
      algebraMap ℝ F (Real.exp (logWeight 2 3 x (standardWeight 3 3 [i.val+1,j.val+1,k.val+1]))) *
        f.val.coeff (cubicMonomial i j k) := by
  rw [TernaryCubic.transform_diagonal_coeff f _ (representationTorus_prod_one standardTorusCompatible3 x),
    cubicMonomial_diagonal_factor,standardTorusLog_triple (n:=3) (scale:=3) x i j k]
  unfold representationTorusEntry standardTorusEntry
  rw [Real.exp_add,Real.exp_add,map_mul,map_mul]

/-- These are the actual weights in the two symmetric Gram matrices,
with the first tensor factor indexed by u. -/
theorem quadricTorus_weight (Q P : Matrix (Fin 4) (Fin 4) F) (x : ℕ → ℝ)
    (u : Fin 2) (i j : Fin 4) :
    let d := representationTorusEntry 4 2 x
    let e := representationTorusEntry 4 4 (fun k=>x (1+k))
    let T := quadricPairTransform Q P (Matrix.diagonal d) (Matrix.diagonal e)
    (if u=0 then T.1 i j else T.2 i j) =
      algebraMap ℝ F (Real.exp (logWeight 4 4 x
        (standardWeight 4 2 [u.val+1]++standardWeight 4 4 [i.val+1,j.val+1]))) *
        (if u=0 then Q i j else P i j) := by
  dsimp only
  have h := quadricPairTransform_diagonal Q P (representationTorusEntry 4 2 x)
    (representationTorusEntry 4 4 (fun k=>x (1+k))) i j
  have hlog : logWeight 4 4 x (standardWeight 4 2 [u.val+1]++standardWeight 4 4 [i.val+1,j.val+1]) =
      standardTorusLog 4 2 x u+
        standardTorusLog 4 4 (fun k=>x (1+k)) i+standardTorusLog 4 4 (fun k=>x (1+k)) j := by
    change logWeight (1+3) 4 x (standardWeight 4 2 [u.val+1]++standardWeight 4 4 [i.val+1,j.val+1])=_
    rw [logWeight_append (r₁:=1) (r₂:=3) x _ _ (standardWeight_length 4 2 _),
      standardTorusLog_list (scale:=4) (n:=4) (fun k=>x (1+k)) i j]
    unfold standardTorusLog
    ring
  rw [hlog,Real.exp_add,Real.exp_add,map_mul,map_mul]
  fin_cases u
  · simpa [representationTorusEntry,standardTorusEntry] using h.1
  · simpa [representationTorusEntry,standardTorusEntry] using h.2

/-- The alternating-matrix action uses the linear-combination index
first, just as in the verified level-five weight table. -/
theorem alternatingTorus_weight (A : AlternatingFive F) (x : ℕ → ℝ) (i j k : Fin 5) :
    let d := representationTorusEntry 5 5 x
    let e := representationTorusEntry 5 5 (fun l=>x (4+l))
    (A.transform (Matrix.diagonal e) (Matrix.diagonal d)).val i j k =
      algebraMap ℝ F (Real.exp (logWeight 8 5 x
        (standardWeight 5 5 [i.val+1]++standardWeight 5 5 [j.val+1,k.val+1]))) * A.val i j k := by
  dsimp only
  rw [AlternatingFive.transform_diagonal_entry]
  have hlog : logWeight 8 5 x (standardWeight 5 5 [i.val+1]++standardWeight 5 5 [j.val+1,k.val+1]) =
      standardTorusLog 5 5 x i+
        standardTorusLog 5 5 (fun l=>x (4+l)) j+standardTorusLog 5 5 (fun l=>x (4+l)) k := by
    change logWeight (4+4) 5 x (standardWeight 5 5 [i.val+1]++standardWeight 5 5 [j.val+1,k.val+1])=_
    rw [logWeight_append (r₁:=4) (r₂:=4) x _ _ (standardWeight_length 5 5 _),
      standardTorusLog_list (scale:=5) (n:=5) (fun l=>x (4+l)) j k]
    unfold standardTorusLog
    ring
  rw [hlog,Real.exp_add,Real.exp_add,map_mul,map_mul]
  rfl

end SelmerRank
