import SelmerRank.QuarticLocalDenominator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localGL2 (g : Matrix (Fin 2) (Fin 2) (LocalField v)) : Prop :=
  (∀ i j, localValuation v (g i j) ≤ 1) ∧ localValuation v g.det = 1

theorem localGL2_det_ne_zero {g : Matrix (Fin 2) (Fin 2) (LocalField v)} (hg : localGL2 v g) :
    g.det ≠ 0 := by
  intro hz
  have h := hg.2
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem localGL2_one : localGL2 v 1 := by
  refine ⟨?_,by simp⟩
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem localGL2_mul {g h : Matrix (Fin 2) (Fin 2) (LocalField v)}
    (hg : localGL2 v g) (hh : localGL2 v h) : localGL2 v (g*h) := by
  refine ⟨?_,by rw [Matrix.det_mul,map_mul,hg.2,hh.2,one_mul]⟩
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((localValuation v).map_add _ _).trans (max_le
    (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hg.1 i 0)).trans (hh.1 0 j))
    (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hg.1 i 1)).trans (hh.1 1 j)))

theorem localGL2_inv {g : Matrix (Fin 2) (Fin 2) (LocalField v)}
    (hg : localGL2 v g) : localGL2 v g⁻¹ := by
  have hdet := localGL2_det_ne_zero v hg
  have he : g⁻¹ = g.det⁻¹ • !![g 1 1,-g 0 1;-g 1 0,g 0 0] := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two]
  refine ⟨?_,?_⟩
  · intro i j
    rw [he,Matrix.smul_apply,smul_eq_mul,map_mul,map_inv₀,hg.2,inv_one,one_mul]
    fin_cases i <;> fin_cases j
    · exact hg.1 1 1
    · simpa using hg.1 0 1
    · simpa using hg.1 1 0
    · exact hg.1 0 0
  · have hh := congrArg (localValuation v) (Matrix.det_nonsing_inv_mul_det g (isUnit_iff_ne_zero.mpr hdet))
    rw [map_mul,hg.2,mul_one,map_one] at hh
    exact hh

theorem localGL2_upper (u : LocalField v) (hu : localValuation v u ≤ 1) :
    localGL2 v !![1,u;0,1] := by
  refine ⟨?_,by simp [Matrix.det_fin_two_of]⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu]

theorem localGL2_lower (u : LocalField v) (hu : localValuation v u ≤ 1) :
    localGL2 v !![1,0;u,1] := by
  refine ⟨?_,by simp [Matrix.det_fin_two_of]⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu]

theorem localGL2_swap : localGL2 v !![0,1;1,0] := by
  refine ⟨?_,by simp [Matrix.det_fin_two_of]⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem BinaryQuartic.transform_localGL2_integral (f : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    (f.transform g).IsLocalIntegral v := by
  let a : LocalIntegers v := ⟨g 0 0,hg.1 0 0⟩
  let b : LocalIntegers v := ⟨g 0 1,hg.1 0 1⟩
  let c : LocalIntegers v := ⟨g 1 0,hg.1 1 0⟩
  let d : LocalIntegers v := ⟨g 1 1,hg.1 1 1⟩
  let t : LocalIntegers v := ⟨g.det⁻¹,by change localValuation v g.det⁻¹ ≤ 1; rw [map_inv₀,hg.2,inv_one]⟩
  let p := ((f.integralLift v hf).substitute a b c d).scaleCoeffs (t^2)
  exact ⟨p.a₀.property,p.a₁.property,p.a₂.property,p.a₃.property,p.a₄.property⟩

theorem BinaryQuartic.transform_localGL2_integral_iff (f : BinaryQuartic (LocalField v))
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    (f.transform g).IsLocalIntegral v ↔ f.IsLocalIntegral v := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  constructor
  · intro h
    have ht := (f.transform g).transform_localGL2_integral v h g⁻¹ (localGL2_inv v hg)
    rwa [BinaryQuartic.transform_mul,Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr (localGL2_det_ne_zero v hg)),
      BinaryQuartic.transform_one] at ht
  · exact fun h => f.transform_localGL2_integral v h g hg

theorem matrix2_diag_pivot_decomposition (g : Matrix (Fin 2) (Fin 2) (LocalField v))
    (hd : g 1 1 ≠ 0)
    (hb : ∀ i j, localValuation v (g i j) ≤ localValuation v (g 1 1)) (hdet : g.det ≠ 0) :
    ∃ t : LocalField v, t ≠ 0 ∧ localValuation v t ≤ 1 ∧
      ∃ u w : Matrix (Fin 2) (Fin 2) (LocalField v), localGL2 v u ∧ localGL2 v w ∧
        g = (g 1 1) • (u * !![t,0;0,1] * w) := by
  let a := g 0 0/g 1 1
  let b := g 0 1/g 1 1
  let c := g 1 0/g 1 1
  have hval : 0 < localValuation v (g 1 1) := (localValuation v).pos_iff.mpr hd
  have hq (i j : Fin 2) : localValuation v (g i j/g 1 1) ≤ 1 := by
    rw [map_div₀,div_le_one₀ hval]
    exact hb i j
  have ht : localValuation v (a-b*c) ≤ 1 := by
    apply ((localValuation v).map_sub _ _).trans
    exact max_le (hq 0 0) (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hq 0 1)).trans (hq 1 0))
  have ht0 : a-b*c ≠ 0 := by
    intro hz
    apply hdet
    rw [Matrix.det_fin_two]
    dsimp [a,b,c] at hz
    field_simp [hd] at hz
    linear_combination hz
  refine ⟨a-b*c,ht0,ht,!![1,b;0,1],!![1,0;c,1],localGL2_upper v b (hq 0 1),localGL2_lower v c (hq 1 0),?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [a,b,c] <;> field_simp [hd]


def matrix2PivotSwap (i : Fin 2) : Matrix (Fin 2) (Fin 2) (LocalField v) :=
  if i = 1 then 1 else !![0,1;1,0]

theorem matrix2PivotSwap_good (i : Fin 2) : localGL2 v (matrix2PivotSwap v i) := by
  unfold matrix2PivotSwap
  split
  · exact localGL2_one v
  · exact localGL2_swap v

theorem matrix2PivotSwap_square (i : Fin 2) :
    matrix2PivotSwap v i * matrix2PivotSwap v i = 1 := by
  unfold matrix2PivotSwap
  split
  · simp
  · apply Matrix.ext
    intro k l
    fin_cases k <;> fin_cases l <;> simp

theorem matrix2PivotSwap_left (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (i k l : Fin 2) :
    (matrix2PivotSwap v i * g) k l = g (if i = 1 then k else 1-k) l := by
  fin_cases i <;> fin_cases k <;> simp [matrix2PivotSwap,Matrix.mul_apply,Fin.sum_univ_two]

theorem matrix2PivotSwap_right (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (i k l : Fin 2) :
    (g * matrix2PivotSwap v i) k l = g k (if i = 1 then l else 1-l) := by
  fin_cases i <;> fin_cases l <;> simp [matrix2PivotSwap,Matrix.mul_apply,Fin.sum_univ_two]

theorem matrix2_local_cartan (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : g.det ≠ 0) :
    ∃ z t : LocalField v, z ≠ 0 ∧ t ≠ 0 ∧ localValuation v t ≤ 1 ∧
      ∃ u w : Matrix (Fin 2) (Fin 2) (LocalField v), localGL2 v u ∧ localGL2 v w ∧
        g = z • (u * !![t,0;0,1] * w) := by
  obtain ⟨ij,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun ij => localValuation v (g ij.1 ij.2)) Finset.univ_nonempty
  have hm (i j : Fin 2) : localValuation v (g i j) ≤ localValuation v (g ij.1 ij.2) := hmax (i,j) (Finset.mem_univ _)
  let r := matrix2PivotSwap v ij.1
  let c := matrix2PivotSwap v ij.2
  let g' := r*g*c
  have hr := matrix2PivotSwap_good v ij.1
  have hc := matrix2PivotSwap_good v ij.2
  have hentry (k l : Fin 2) : g' k l =
      g (if ij.1 = 1 then k else 1-k) (if ij.2 = 1 then l else 1-l) := by
    dsimp [g',r,c]
    rw [matrix2PivotSwap_right,matrix2PivotSwap_left]
  have hpivot : g' 1 1 = g ij.1 ij.2 := by
    rw [hentry]
    have he (i : Fin 2) : (if i = 1 then (1 : Fin 2) else 1-1) = i := by fin_cases i <;> decide
    rw [he,he]
  have hp : g' 1 1 ≠ 0 := by
    intro hz
    rw [hpivot] at hz
    have he (i j : Fin 2) : g i j = 0 := by
      have hh := hm i j
      rw [hz,map_zero,nonpos_iff_eq_zero] at hh
      exact (localValuation v).zero_iff.mp hh
    apply hg
    have he' : g = 0 := Matrix.ext fun i j => he i j
    rw [he',Matrix.det_zero]
  have hg' : g'.det ≠ 0 := by
    dsimp [g']
    rw [Matrix.det_mul,Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (localGL2_det_ne_zero v hr) hg) (localGL2_det_ne_zero v hc)
  obtain ⟨t,ht,htv,u,w,hu,hw,he⟩ := matrix2_diag_pivot_decomposition v g' hp
    (fun k l => by rw [hentry,hpivot]; exact hm _ _) hg'
  refine ⟨g' 1 1,t,hp,ht,htv,r*u,w*c,localGL2_mul v hr hu,localGL2_mul v hw hc,?_⟩
  have hre : r*r = 1 := matrix2PivotSwap_square v ij.1
  have hce : c*c = 1 := matrix2PivotSwap_square v ij.2
  calc
    g = r*g'*c := by
      dsimp [g']
      calc
        g = (r*r)*g*(c*c) := by rw [hre,hce,Matrix.one_mul,Matrix.mul_one]
        _ = r*(r*g*c)*c := by simp only [Matrix.mul_assoc]
    _ = _ := by
      conv_lhs => rw [he]
      rw [Matrix.mul_smul,Matrix.smul_mul]
      simp only [Matrix.mul_assoc]

theorem localGL2_diag_unit (t : LocalField v) (ht : localValuation v t = 1) :
    localGL2 v !![t,0;0,1] := by
  refine ⟨?_,by simp [Matrix.det_fin_two_of,ht]⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ht]

def localUniformizerPow (k : ℕ) : LocalField v :=
  algebraMap K (LocalField v) ((globalUniformizer v)^(k:ℤ):Kˣ)

theorem localUniformizerPow_value (k : ℕ) :
    localValuation v (localUniformizerPow v k) = residueThreshold k :=
  localValuation_uniformizer v _

theorem localUniformizerPow_nonzero (k : ℕ) : localUniformizerPow v k ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr (Units.ne_zero _)

set_option maxHeartbeats 500000 in
theorem matrix2_local_cartan_pow (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : g.det ≠ 0) :
    ∃ (z : LocalField v) (k : ℕ), z ≠ 0 ∧
      ∃ u w : Matrix (Fin 2) (Fin 2) (LocalField v), localGL2 v u ∧ localGL2 v w ∧
        g = z • (u * !![localUniformizerPow v k,0;0,1] * w) := by
  obtain ⟨z,t,hz,ht,htv,u,w,hu,hw,he⟩ := matrix2_local_cartan v g hg
  let tInt : LocalIntegers v := ⟨t,htv⟩
  have htInt : tInt ≠ 0 := fun h => ht (show t = 0 from congrArg (fun a : LocalIntegers v => (a : LocalField v)) h)
  let k := localNatOrder v tInt
  have htk : localValuation v t = residueThreshold k := localNatOrder_val v tInt htInt
  let c := t/localUniformizerPow v k
  have hc : localValuation v c = 1 := by
    rw [show c = t/localUniformizerPow v k from rfl,map_div₀,htk,localUniformizerPow_value,
      div_self (show residueThreshold k ≠ 0 from WithZero.exp_ne_zero)]
  let D : Matrix (Fin 2) (Fin 2) (LocalField v) := !![c,0;0,1]
  have hD : localGL2 v D := localGL2_diag_unit v c hc
  refine ⟨z,k,hz,u,D*w,hu,localGL2_mul v hD hw,?_⟩
  have he' : (!![t,0;0,1] : Matrix (Fin 2) (Fin 2) (LocalField v)) =
      !![localUniformizerPow v k,0;0,1]*D := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [D]
    change t = localUniformizerPow v k * (t/localUniformizerPow v k)
    rw [← mul_div_assoc]
    exact (mul_div_cancel_left₀ t (localUniformizerPow_nonzero v k)).symm
  rw [he,he']
  simp only [Matrix.mul_assoc]

theorem quartic_cartan_denominator_bound (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant ≠ 0) (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : g.det ≠ 0)
    (hfg : (f.transform g).IsLocalIntegral v) :
    ∃ (z : LocalField v) (k : ℕ), z ≠ 0 ∧ k ≤ localNatOrder v (f.integralLift v hf).discInvariant ∧
      ∃ u w : Matrix (Fin 2) (Fin 2) (LocalField v), localGL2 v u ∧ localGL2 v w ∧
        g = z • (u * !![localUniformizerPow v k,0;0,1] * w) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨z,k,hz,u,w,hu,hw,he⟩ := matrix2_local_cartan_pow v g hg
  let f' := f.transform u
  have hf' : f'.IsLocalIntegral v := f.transform_localGL2_integral v hf u hu
  have hf'_disc : f'.discInvariant = f.discInvariant := by
    unfold f' BinaryQuartic.discInvariant
    rw [f.transform_I u (localGL2_det_ne_zero v hu),f.transform_J u (localGL2_det_ne_zero v hu)]
  have hfg' : (f'.transform !![localUniformizerPow v k,0;0,1]).IsLocalIntegral v := by
    have hs : z • (u * !![localUniformizerPow v k,0;0,1] * w) =
        (z • 1)*(u * !![localUniformizerPow v k,0;0,1] * w) := by rw [Matrix.smul_mul,Matrix.one_mul]
    rw [he,hs,← BinaryQuartic.transform_mul,BinaryQuartic.transform_scalar f z hz,
      ← BinaryQuartic.transform_mul,← BinaryQuartic.transform_mul] at hfg
    exact (BinaryQuartic.transform_localGL2_integral_iff v _ w hw).mp hfg
  have hk := quartic_diagonal_denominator_le_discOrder v f' hf' (hf'_disc.trans_ne hd)
    (localUniformizerPow v k) (localUniformizerPow_nonzero v k) k (localUniformizerPow_value v k) hfg'
  have he' : (f'.integralLift v hf').discInvariant = (f.integralLift v hf).discInvariant := by
    apply Subtype.ext
    rw [BinaryQuartic.integralLift_discInvariant,BinaryQuartic.integralLift_discInvariant,hf'_disc]
  rw [he'] at hk
  exact ⟨z,k,hz,hk,u,w,hu,hw,he⟩

end SelmerRank
