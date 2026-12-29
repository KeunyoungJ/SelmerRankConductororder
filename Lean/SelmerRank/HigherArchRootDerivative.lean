import SelmerRank.HigherArchCalibration
import SelmerRank.HigherRootScale
import SelmerRank.QuarticArchWindowMass

/-! Strict derivatives for both exterior real root branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Topology
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative

def rootParam (b : Bool) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if b then ![z 0,-archLeast (z 0) (-z 1)] else lowParam z

theorem rootParam_inverse (b : Bool) (z : Fin 2 → ℝ) (hz : threeReal (z 0) (z 1)) :
    QuarticChartFamily.pointX.parameters (rootParam b z) = z ∧
    0 < 3*(rootParam b z 1)^2 + rootParam b z 0 ∧
    (if b then 0 < rootParam b z 1 else rootParam b z 1 < 0) := by
  cases b
  · exact ⟨lowParam_inverse z hz, (archLeast_graph hz).2.2, (archLeast_graph hz).2.1⟩
  · have hn : threeReal (z 0) (-z 1) := by simpa [threeReal] using hz
    obtain ⟨h,h₁,h₂⟩ := archLeast_graph hn
    simp only [rootParam, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_sq, neg_pos]
    refine ⟨?_,h₂,h₁⟩
    funext i
    fin_cases i
    · rfl
    · change -(-archLeast (z 0) (-z 1))^3-z 0*(-archLeast (z 0) (-z 1)) = z 1
      linarith

theorem rootParam_left (b : Bool) (s : Fin 2 → ℝ)
    (hs : threeReal (s 0) (-(s 1)^3-s 0*s 1))
    (hd : 0 < 3*(s 1)^2+s 0)
    (hb : if b then 0 < s 1 else s 1 < 0) :
    rootParam b (QuarticChartFamily.pointX.parameters s) = s := by
  funext i
  fin_cases i
  · cases b <;> rfl
  cases b
  · change archLeast (s 0) (-(s 1)^3-s 0*s 1) = s 1
    exact ((archLeast_iff hs).mpr ⟨by ring,hb,hd⟩).symm
  · have hn : threeReal (s 0) (-(-(s 1)^3-s 0*s 1)) := by unfold threeReal at *; rw [neg_sq]; exact hs
    change -archLeast (s 0) (-(-(s 1)^3-s 0*s 1)) = s 1
    rw [← (archLeast_iff (x := -s 1) hn).mpr ⟨by ring,neg_neg_of_pos hb,by simpa using hd⟩,neg_neg]


theorem rootParam_derivative (b : Bool) (z : Fin 2 → ℝ) (hz : threeReal (z 0) (z 1)) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), HasStrictFDerivAt (rootParam b) L z := by
  let s := rootParam b z
  obtain ⟨he,hd,hb⟩ := rootParam_inverse b z hz
  obtain ⟨L,hL,hdet⟩ := QuarticChartFamily.pointX.parameter_derivative s
  have hu : IsUnit (LinearMap.det L.toLinearMap) := by
    rw [isUnit_iff_ne_zero]
    change L.det ≠ 0
    rw [hdet]
    exact neg_ne_zero.mpr hd.ne'
  let A := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have hA : A.toContinuousLinearMap = L :=
    ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply hu v
  have h : HasStrictFDerivAt QuarticChartFamily.pointX.parameters A.toContinuousLinearMap s :=
    hA.symm ▸ hL
  have h1 : ∀ᶠ t in 𝓝 s, threeReal (t 0) (-(t 1)^3-t 0*t 1) :=
    h.continuousAt (threeRoots_open.mem_nhds (show QuarticChartFamily.pointX.parameters s ∈
      threeRoots by rw [he]; exact hz))
  have h2 : ∀ᶠ t in 𝓝 s, 0 < 3*(t 1)^2+t 0 :=
    (continuousAt_const.eventually_lt (show ContinuousAt (fun t : Fin 2 → ℝ => 3*(t 1)^2+t 0) s by
      fun_prop) hd)
  have h3 : ∀ᶠ t in 𝓝 s, if b then 0 < t 1 else t 1 < 0 := by
    cases b
    · exact (continuousAt_apply 1 s).eventually_lt continuousAt_const hb
    · exact continuousAt_const.eventually_lt (continuousAt_apply 1 s) hb
  have hi := h.to_local_left_inverse (g := rootParam b) (by
    filter_upwards [h1,h2,h3] with t h₁ h₂ h₃ using rootParam_left b t h₁ h₂ h₃)
  rw [he] at hi
  exact ⟨_,hi⟩

def rootBranch (b : Bool) (p : Fin 2 → ℝ) := rootSection (rootParam b p 0) (rootParam b p 1)

theorem root_chart (b : Bool) (z : Fin 2 → ℝ) (hz : threeReal (z 0) (z 1)) :
    ∃ M : (Axis 18 → ℝ) →L[ℝ] (Axis 18 → ℝ),
      HasStrictFDerivAt (HigherWeilLocalCharts.four.chart (rootBranch b)) M (base 18 z) ∧
      M.det = (QuadricWeilCalibration.sectionJacobian:ℝ) := by
  obtain ⟨L,hL⟩ := rootParam_derivative b z hz
  let f := fun p : Fin 2 → ℝ => rootSection (p 0) (p 1)
  have hf : ContDiffAt ℝ 1 f (rootParam b z) := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [f,rootSection] <;> fun_prop
  apply calibrated_four _ _ _ ((hf.hasStrictFDerivAt one_ne_zero).comp z hL)
  filter_upwards [threeRoots_open.mem_nhds (show z ∈ threeRoots from hz)] with p hp
  have e := (rootParam_inverse b p hp).1
  have he : -(rootParam b p 1)^3-rootParam b p 0*rootParam b p 1=p 1 := congrFun e 1
  change HigherWeilNormalized.invFour (rootSection (rootParam b p 0) (rootParam b p 1)) = p
  rw [inv_root _ (p 1) _ (by linarith)]
  funext i
  fin_cases i
  · exact congrFun e 0
  · rfl

end SelmerRank.HigherSiegel
