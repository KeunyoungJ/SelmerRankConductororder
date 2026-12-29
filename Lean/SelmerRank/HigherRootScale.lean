import SelmerRank.HigherArchScale
import SelmerRank.QuarticScaledBounds

/-! The extra degree-four real component in the three-real-root case.
The choice of a root does not change the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open HigherWeilNormalized WeilPairAction QuarticPoint

def rootSection (A u : ℝ) : Fin 20 → ℝ :=
  ![0,0,1,0,0,0,-1,0,0,0,-2*(3*u^2+A),-3*u,0,0,-2,0,0,0,1,0]

def rootSpan (s : ℝ) : Fin 2 → ℝ := ![s⁻¹^5,s⁻¹^7]
def rootGram (s : ℝ) : Fin 4 → ℝ := ![1,s^4,s^6,s^2]

theorem det_root (s : ℝ) (hs : s ≠ 0) :
    (diagonal (rootSpan s)).det * (diagonal (rootGram s)).det = 1 := by
  simp [det_diagonal,Fin.prod_univ_succ,rootSpan,rootGram]
  field_simp

theorem scale_root (s : ℝ) (hs : s ≠ 0) (A u : ℝ) :
    quadricVectorTransform (rootSection A u)
      (diagonal (rootSpan s)) (diagonal (rootGram s)) =
        s • rootSection (A/s^8) (u/s^4) := by
  funext i
  rw [quadricVectorTransform_diagonal]
  fin_cases i <;> simp [quadricTorusIndex,quadricIndexPair,rootSection,rootSpan,rootGram] <;>
    field_simp

theorem section_norm_root (s : ℝ) (hs : s ≠ 0) (A B u C : ℝ)
    (hA : |A| ≤ C*|s|^8) (hB : |B| ≤ C*|s|^12) (hu : u^3+A*u+B=0) :
    ∃ g : QuadricWeilGroup.GroupFour ℝ, ∀ i,
      ‖(four ℝ).act g (rootSection A u) i‖ ≤ (6+14*C)*|s| := by
  obtain ⟨y,hy,hz⟩ := (four ℝ).lift (diagonal (rootSpan s)) (diagonal (rootGram s))
    (by rw [pow_one]; exact det_root s hs)
  refine ⟨((four ℝ).project y)⁻¹,fun i => ?_⟩
  rw [(four ℝ).act_project,hy,hz,show (four ℝ).transform = quadricVectorTransform from rfl,
    scale_root s hs,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₁ : |A/s^8| ≤ C := by rw [abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr hs) _)]; exact hA
  have h₂ : |B/s^12| ≤ C := by rw [abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr hs) _)]; exact hB
  have hc := (abs_nonneg _).trans h₁
  obtain ⟨hx,hxx⟩ := realRoot_bound _ _ (u/s^4) C h₁ h₂ (by field_simp; linear_combination hu)
  have hb : |3*(u/s^4)^2+A/s^8| ≤ 3*(1+2*C)+C := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 3*(u/s^4)^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hxx (by norm_num)) h₁
  fin_cases i <;> simp [rootSection,abs_mul] <;> linarith

theorem root_resolvent (A u : ℝ) :
    quadricResolventQuartic (quadricCoordinates (rootSection A u)).1
      (quadricCoordinates (rootSection A u)).2 =
      ⟨16,0,-32*(3*u),0,16*((3*u)^2-4*(3*u^2+A))⟩ := by
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [quadricResolventQuartic_eval,quadricResolvent]
  have hm : x • (quadricCoordinates (rootSection A u)).1+
      y • (quadricCoordinates (rootSection A u)).2 =
      !![-2*(3*u^2+A)*y,-3*u*y,x,0;
        -3*u*y,-2*y,0,-x;
        x,0,0,y;
        0,-x,y,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadricCoordinates,rootSection,
      Matrix.add_apply,smul_eq_mul] <;> ring
  rw [hm,Matrix.det_succ_row _ (2:Fin 4),Fin.sum_univ_four]
  simp [BinaryQuartic.eval,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  ring

theorem inv_root (A B u : ℝ) (hu : u^3+A*u+B=0) :
    invFour (rootSection A u) = ![A,B] := by
  have h := quadricInvariantPair_eval (rootSection A u)
  dsimp only at h
  rw [root_resolvent] at h
  funext i
  fin_cases i <;> simp [invFour,h.1,h.2,BinaryQuartic.I,BinaryQuartic.J]
  · ring
  · linear_combination -hu


variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed

theorem arch_root_bound (a : IntegralContent K) :
    ∃ H : ℝ, 0 < H ∧ ∀ Z : ℝ, 0 < Z → ∀ p, quarticShellSlice a Z p →
      ∀ (v : InfinitePlace K) (A B u : ℝ), quarticArchReal v A = (archPairCurve p v).a₄ →
      quarticArchReal v B = (archPairCurve p v).a₆ → u^3+A*u+B=0 →
      ∃ g : QuadricWeilGroup.GroupFour ℝ, ∀ i,
        ‖(four ℝ).act g (rootSection A u) i‖ ≤ H * height K (Real.log Z/24) := by
  obtain ⟨C,hC,h⟩ := quarticShellSlice_scale a
  refine ⟨6+14*C,by positivity,fun Z hZ p hp v A B u hA hB hu => ?_⟩
  let s := height K (Real.log Z/24)
  have hs : 0 < s := Real.exp_pos _
  have ht : |s|^4 = archQuarticScale K Z := by
    rw [abs_of_pos hs]
    simpa only [show (6:ℝ)*((4:ℕ):ℝ) = 24 by norm_num] using height_scale (K:=K) 4 (by decide) Z hZ
  obtain ⟨ha,hb⟩ := h Z hZ p hp v
  rw [←ht,←pow_mul,←hA,quarticArchReal_norm] at ha
  rw [←ht,←pow_mul,←hB,quarticArchReal_norm] at hb
  have hroot := section_norm_root s hs.ne' A B u C ha hb hu
  rw [abs_of_pos hs] at hroot
  exact hroot

end SelmerRank.HigherSiegel
