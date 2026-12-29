import SelmerRank.HigherSiegelActual
import SelmerRank.WeilPairAction

/-! Inverse transpose on the determinant kernel and its quotient. This
implements the left-action convention for the standard lower triangular
unipotents and positive diagonal powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent
variable {F : Type} [Field F] {m n k : ℕ}

def dualGL (n : ℕ) : GL (Fin n) F →* GL (Fin n) F where
  toFun g :=
    ⟨(g⁻¹).val.transpose,g.val.transpose,
      by rw [←transpose_mul,←GeneralLinearGroup.coe_mul,mul_inv_cancel,GeneralLinearGroup.coe_one,transpose_one],
      by rw [←transpose_mul,←GeneralLinearGroup.coe_mul,inv_mul_cancel,GeneralLinearGroup.coe_one,transpose_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' := by
    intro x y
    apply Units.ext
    change ((x*y)⁻¹).val.transpose = (x⁻¹).val.transpose * (y⁻¹).val.transpose
    rw [_root_.mul_inv_rev,GeneralLinearGroup.coe_mul,transpose_mul]

theorem dualGL_involutive (g : GL (Fin n) F) : dualGL n (dualGL n g) = g := by
  apply Units.ext
  change g.val.transpose.transpose = g.val
  rw [transpose_transpose]

theorem dualGL_det (g : GL (Fin n) F) : GeneralLinearGroup.det (dualGL n g) =
    (GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change (g⁻¹).val.transpose.det = ((GeneralLinearGroup.det g)⁻¹).val
  rw [det_transpose,←map_inv]
  rfl

theorem dualGL_continuous [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (dualGL (F:=F) n) := by
  have hc : Continuous (fun g : GL (Fin n) F => g.val) := Units.continuous_val
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun g : GL (Fin n) F => (g⁻¹).val.transpose)
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun g : GL (Fin n) F => (g⁻¹).val j i)
    exact (continuous_apply i).comp ((continuous_apply j).comp (hc.comp continuous_inv))
  · change Continuous (fun g : GL (Fin n) F => g.val.transpose)
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun g : GL (Fin n) F => g.val j i)
    exact (continuous_apply i).comp ((continuous_apply j).comp hc)

def dualKer (m n k : ℕ) : Ker F m n k →* Ker F m n k where
  toFun h := ⟨(dualGL m h.val.1,dualGL n h.val.2),by
    change (GeneralLinearGroup.det _ ^ k * GeneralLinearGroup.det _) = 1
    rw [dualGL_det,dualGL_det,inv_pow,←mul_inv]
    exact inv_eq_one.mpr h.property⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))

theorem dualKer_involutive (x : Ker F m n k) : dualKer m n k (dualKer m n k x) = x :=
  Subtype.ext (Prod.ext (dualGL_involutive _) (dualGL_involutive _))

theorem dualKer_continuous [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (dualKer (F:=F) m n k) := by
  apply Continuous.subtype_mk
  exact ((dualGL_continuous (n:=m)).comp continuous_subtype_val.fst).prodMk
    ((dualGL_continuous (n:=n)).comp continuous_subtype_val.snd)

theorem dualGL_scalar (t : Fˣ) :
    dualGL m (GeneralLinearGroup.scalar (Fin m) t) = GeneralLinearGroup.scalar (Fin m) t⁻¹ := by
  apply Units.ext
  change ((GeneralLinearGroup.scalar (Fin m) t)⁻¹).val.transpose = _
  rw [←map_inv,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,diagonal_transpose]

theorem dual_center {a b : ℤ} (h : (m:ℤ)*k*a+(n:ℤ)*b=0) (t : Fˣ) :
    dualKer m n k (matrixCentralTorus m n k a b h t) = matrixCentralTorus m n k a b h t⁻¹ := by
  apply Subtype.ext
  apply Prod.ext
  · exact (dualGL_scalar _).trans (congrArg (GeneralLinearGroup.scalar _) (inv_zpow t a).symm)
  · exact (dualGL_scalar _).trans (congrArg (GeneralLinearGroup.scalar _) (inv_zpow t b).symm)

variable {a b : ℤ} (h : (m:ℤ)*k*a+(n:ℤ)*b=0)
abbrev Center (F : Type) [Field F] {m n k : ℕ} {a b : ℤ} (h : (m:ℤ)*k*a+(n:ℤ)*b=0) :=
  (matrixCentralTorus (F:=F) m n k a b h).range

def dualQuot : (Ker F m n k ⧸ Center F h) →* (Ker F m n k ⧸ Center F h) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (Center F h)).comp (dualKer m n k)) (by
    rintro _ ⟨t,rfl⟩
    change QuotientGroup.mk' (Center F h) (dualKer m n k (matrixCentralTorus m n k a b h t)) = 1
    rw [dual_center]
    exact QuotientGroup.eq_one_iff _ |>.mpr ⟨_,rfl⟩)

theorem dualQuot_mk (x : Ker F m n k) :
    dualQuot h (QuotientGroup.mk' (Center F h) x) =
      QuotientGroup.mk' (Center F h) (dualKer m n k x) := rfl

theorem dualQuot_continuous [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (dualQuot (F:=F) h) := by
  apply (QuotientGroup.isQuotientMap_mk (Center F h)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp dualKer_continuous

theorem dualQuot_inv (x : Ker F m n k) :
    dualQuot h (QuotientGroup.mk' (Center F h) (dualKer m n k x)) =
      QuotientGroup.mk' (Center F h) x := by rw [dualQuot_mk,dualKer_involutive]

variable {K : Type} [Field K] [NumberField K] [NeZero m] [NeZero n]

def dualProj (p : Projection K (fun v => Ker v.Completion m n k ⧸ Center v.Completion h) m n k)
    (he : ∀ v, p.proj v = QuotientGroup.mk' (Center v.Completion h)) :
    Projection K (fun v => Ker v.Completion m n k ⧸ Center v.Completion h) m n k where
  proj v := (p.proj v).comp (dualKer m n k)
  cproj v := (p.cproj v).comp dualKer_continuous
  entry v g i := p.entry v (dualQuot h g) i
  centry v i := (p.centry v i).comp (dualQuot_continuous h)
  recover v x hx hy := by
    rw [MonoidHom.comp_apply,he,dualQuot_inv,←he]
    exact p.recover v x hx hy

def fourDual (K : Type) [Field K] [NumberField K] :=
  dualProj (a:= -2) (b:=1) (by decide) (fourProj (K:=K)) (fun _ => rfl)

def fiveDual (K : Type) [Field K] [NumberField K] :=
  dualProj (a:=1) (b:= -2) (by decide) (fiveProj (K:=K)) (fun _ => rfl)

def fourTorus (u : Fin 4 → ℕ) : QuadricWeilBeta.Arch K :=
  split 4 (by decide) (by decide) (fourDual K) (firstFour u) (secondFour u)

def fiveTorus (u : Fin 8 → ℕ) : PfaffianWeilBeta.Arch K :=
  split 5 (by decide) (by decide) (fiveDual K) (firstFive u) (secondFive u)

open WeilPairAction

theorem four_action (u : Fin 4 → ℕ) (v : InfinitePlace K)
    (x : Fin 20 → v.Completion) (i : Fin 20) :
    (four v.Completion).act (fourTorus u v) x i =
      power v (trace 4 (firstFour u) (quadricTorusIndex i).1 +
        trace 4 (secondFour u) (quadricTorusIndex i).2.1 +
        trace 4 (secondFour u) (quadricTorusIndex i).2.2) * x i := by
  let g := make (k:=1) (torus v 4 (firstFour u)) (torus v 4 (secondFour u))
    (torus_det v 4 (by decide) _) (torus_det v 4 (by decide) _)
  have h : (fourTorus u v) = (four v.Completion).project (dualKer 2 4 1 g) := rfl
  rw [h,←inv_inv ((four v.Completion).project _),←map_inv,Chart.act_project]
  change quadricVectorTransform x (diagonal (fun j => power v (trace 4 (firstFour u) j))).transpose
    (diagonal (fun j => power v (trace 4 (secondFour u) j))).transpose i = _
  rw [diagonal_transpose,diagonal_transpose,quadricVectorTransform_diagonal]
  unfold power
  rw [zpow_add₀ (by norm_num),zpow_add₀ (by norm_num),map_mul,map_mul]

local instance completion_charZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem five_action (u : Fin 8 → ℕ) (v : InfinitePlace K)
    (x : Fin 50 → v.Completion) (i : Fin 50) :
    (five v.Completion).act (fiveTorus u v) x i =
      power v (trace 5 (secondFive u) (pfaffianTorusIndex i).1 +
        trace 5 (firstFive u) (pfaffianTorusIndex i).2.1 +
        trace 5 (firstFive u) (pfaffianTorusIndex i).2.2) * x i := by
  let g := make (k:=2) (torus v 5 (firstFive u)) (torus v 5 (secondFive u))
    (torus_det v 5 (by decide) _) (torus_det v 5 (by decide) _)
  have h : (fiveTorus u v) = (five v.Completion).project (dualKer 5 5 2 g) := rfl
  rw [h,←inv_inv ((five v.Completion).project _),←map_inv,Chart.act_project]
  change pfaffianVectorTransform x (diagonal (fun j => power v (trace 5 (secondFive u) j))).transpose
    (diagonal (fun j => power v (trace 5 (firstFive u) j))).transpose i = _
  rw [diagonal_transpose,diagonal_transpose,pfaffianVectorTransform_diagonal]
  unfold power
  rw [zpow_add₀ (by norm_num),zpow_add₀ (by norm_num),map_mul,map_mul]

theorem trace_formula {d : ℕ} (s : ℕ) (l : Fin d → ℕ) (i : Fin (d+1)) :
    trace s l i = ∑ j : Fin d, ((if j.val < i.val then (s:ℤ) else 0) -
      (s/(d+1):ℕ) * ((d-j.val:ℕ):ℤ)) * (l j:ℤ) := by
  have ht : (s:ℤ) * (exponent l i:ℤ) =
      ∑ j : Fin d, (if j.val < i.val then (s:ℤ) else 0) * (l j:ℤ) := by
    unfold exponent
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have he := trace_diff s l i 0
  simp only [show exponent l 0 = 0 by simp [exponent],Nat.cast_zero,sub_zero,ht] at he
  have h₀ : trace s l 0 = -(∑ j : Fin d, ((s/(d+1):ℕ):ℤ) * ((d-j.val:ℕ):ℤ) * (l j:ℤ)) := by
    unfold HigherUnipotent.trace traceFreeExponent
    have hn (j : Fin d) : (0 : Fin (d+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [traceFreeWeight,hn,ite_false,zero_sub,neg_mul,Finset.sum_neg_distrib]
    congr 1
    simp only [exponent,Nat.cast_sum,Finset.mul_sum,Fin.val_succ]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum,mul_assoc]
    congr 2
    simp only [Nat.cast_ite,Nat.cast_zero,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
    rw [mul_zero,add_zero]
    simp only [Nat.lt_succ_iff]
    congr 1
    have hc : (Finset.univ.filter (fun k : Fin d => j.val ≤ k.val)).card = d-j.val := by
      rw [show (Finset.univ.filter (fun k : Fin d => j.val ≤ k.val)) = Finset.Ici j by ext; simp]
      simp
    rw [hc]
  simp only [sub_mul,Finset.sum_sub_distrib]
  linarith

def axisWeight (s d : ℕ) (i : Fin (d+1)) (j : Fin d) : ℤ :=
  (if j.val < i.val then (s:ℤ) else 0) - (s/(d+1):ℕ) * ((d-j.val:ℕ):ℤ)

def weightFour (i : Fin 20) (j : Fin 4) : ℤ :=
  let p := quadricTorusIndex i
  Fin.cases (axisWeight 4 1 p.1 0)
    (fun k => axisWeight 4 3 p.2.1 k + axisWeight 4 3 p.2.2 k) j

def weightFive (i : Fin 50) (j : Fin 8) : ℤ :=
  let p := pfaffianTorusIndex i
  Fin.addCases (fun k => axisWeight 5 4 p.1 k)
    (fun k => axisWeight 5 4 p.2.1 k + axisWeight 5 4 p.2.2 k) j

theorem weightFour_table (i : Fin 20) (j : Fin 4) :
    weightFour i j = (cuspData4.weights.getD i.val []).getD j.val 0 := by decide +revert

theorem weightFive_table (i : Fin 50) (j : Fin 8) :
    weightFive i j = (cuspData5.weights.getD i.val []).getD j.val 0 := by decide +revert

theorem exponentFour (u : Fin 4 → ℕ) (i : Fin 20) :
    trace 4 (firstFour u) (quadricTorusIndex i).1 +
        trace 4 (secondFour u) (quadricTorusIndex i).2.1 +
        trace 4 (secondFour u) (quadricTorusIndex i).2.2 =
      ∑ j, weightFour i j * (u j : ℤ) := by
  rw [trace_formula,trace_formula,trace_formula,Fin.sum_univ_succ (fun j => weightFour i j * (u j:ℤ))]
  simp only [weightFour,Fin.cases_zero,Fin.cases_succ,axisWeight,firstFour,secondFour,add_mul,
    Finset.sum_add_distrib,Fin.sum_univ_one]
  ring

theorem exponentFive (u : Fin 8 → ℕ) (i : Fin 50) :
    trace 5 (secondFive u) (pfaffianTorusIndex i).1 +
        trace 5 (firstFive u) (pfaffianTorusIndex i).2.1 +
        trace 5 (firstFive u) (pfaffianTorusIndex i).2.2 =
      ∑ j, weightFive i j * (u j : ℤ) := by
  rw [trace_formula,trace_formula,trace_formula,Fin.sum_univ_add (a:=4) (b:=4) (fun j => weightFive i j * (u j:ℤ))]
  simp only [weightFive,Fin.addCases_left,Fin.addCases_right,axisWeight,firstFive,secondFive,add_mul,
    Finset.sum_add_distrib]
  ring

theorem scale_log {d r : ℕ} (s : ℕ) (hs : 0 < s) (D : CuspData)
    (u : Fin r → ℕ) (v : InfinitePlace K) (i : Fin d) (x : v.Completion) :
    ‖power v (∑ j, (D.weights.getD i.val []).getD j.val 0 * (u j:ℤ)) * x‖ =
      Real.exp (logWeight r s (cuspLogCoordinates (radii (spacing K s) u)) (D.weights.getD i.val []) /
        (Module.finrank ℚ K:ℝ)) * ‖x‖ := by
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have h₁ : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [norm_mul,power,quarticArchReal_norm,abs_of_pos (by positivity)]
  congr 1
  rw [←Real.exp_log (by positivity : 0 < (4:ℝ) ^ (∑ j, (D.weights.getD i.val []).getD j.val 0 * (u j:ℤ))),Real.log_zpow]
  unfold logWeight
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [cuspLogCoordinates,Fin.isLt,dite_true,Fin.eta,radii,Real.log_exp,spacing,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast]
  rw [Finset.sum_mul,Finset.sum_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  field_simp

theorem norm_four (u : Fin 4 → ℕ) (v : InfinitePlace K) (x : Fin 20 → v.Completion) (i : Fin 20) :
    ‖(four v.Completion).act (fourTorus u v) x i‖ =
      Real.exp (logWeight 4 4 (cuspLogCoordinates (radii (spacing K 4) u))
        (cuspData4.weights.getD i.val []) / (Module.finrank ℚ K:ℝ)) * ‖x i‖ := by
  rw [four_action,exponentFour]
  simp_rw [weightFour_table]
  exact scale_log 4 (by decide) cuspData4 u v i _

theorem norm_five (u : Fin 8 → ℕ) (v : InfinitePlace K) (x : Fin 50 → v.Completion) (i : Fin 50) :
    ‖(five v.Completion).act (fiveTorus u v) x i‖ =
      Real.exp (logWeight 8 5 (cuspLogCoordinates (radii (spacing K 5) u))
        (cuspData5.weights.getD i.val []) / (Module.finrank ℚ K:ℝ)) * ‖x i‖ := by
  rw [five_action,exponentFive]
  simp_rw [weightFive_table]
  exact scale_log 5 (by decide) cuspData5 u v i _

end SelmerRank.HigherSiegel
