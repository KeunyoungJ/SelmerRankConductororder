import SelmerRank.CubicArchStabilizerCard
import SelmerRank.ShortFiveSurjective
import SelmerRank.EllipticNorm
import SelmerRank.QuarticRealRoots

/-! A real five-torsion point and surjectivity of real multiplication
by five. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open WeierstrassCurve Polynomial Filter
open scoped Classical
namespace SelmerRank.HigherSiegel
variable (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]

theorem real_five_surjective (P : W.toAffine.Point) :
    ∃ Q : W.toAffine.Point, 5 • Q = P := by
  let : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
  let V := W⁄ℂ
  let : V.IsShortNF := ⟨by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map]⟩
  let : V.IsElliptic := by
    change (W.map (algebraMap ℝ ℂ)).IsElliptic
    infer_instance
  obtain ⟨R,hR⟩ := shortFiveMultiplication_surjective V (finiteExtensionPointMap W P)
  change 5 • R = _ at hR
  have he : 5 • ellipticNorm W R = 2 • P := by
    rw [←map_nsmul,hR,ellipticNorm_of_base,Complex.finrank_real_complex]
  refine ⟨P-2 • ellipticNorm W R,?_⟩
  rw [nsmul_sub,←mul_nsmul,mul_comm (2:ℕ),mul_nsmul,he]
  abel

theorem real_five_seed :
    ∃ Q : W.toAffine.Point, Q ≠ 0 ∧ 5 • Q = 0 := by
  have hD : 4*W.a₄^3+27*W.a₆^2 ≠ 0 := by
    have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W:=W))
    rw [Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  obtain ⟨x⟩ := CubicFlex.real_exists W.a₄ W.a₆
  have hx : shortPsi3 W x.val=0 := by
    change 12*x.val*CubicFlex.rhs W.a₄ W.a₆ x.val - (3*x.val^2+W.a₄)^2 = 0
    rw [←CubicFlex.psi_eq]
    exact x.property.1
  have hr : shortRhs W x.val ≠ 0 := CubicFlex.rhs_ne _ _ _ hD x.property.1
  have h₀ : (shortPsi5Poly W).eval x.val < 0 := by
    rw [shortPsi5Poly_eval,shortPsi5,shortPsi4Factor,hx]
    nlinarith [sq_pos_of_ne_zero hr,sq_pos_of_ne_zero (pow_ne_zero 2 hr)]
  have hp : 0 < (shortPsi5Poly W).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [shortPsi5Poly_degree]; decide)
  have hl := ((shortPsi5Poly_top W).degree_leading (by norm_num)).2
  have ht := (shortPsi5Poly W).tendsto_atTop_of_leadingCoeff_nonneg hp (by rw [hl]; norm_num)
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop x.val).and (ht.eventually_gt_atTop 0)).exists
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hb.le (shortPsi5Poly W).continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((shortPsi5Poly W).eval x.val) ((shortPsi5Poly W).eval b) from ⟨h₀.le,hb'.le⟩)
  have hz' : x.val < z := hz.1.lt_of_ne (fun h => h₀.ne (h ▸ he))
  have hψ := CubicFlex.real_larger _ _ hD x z hz'
  rw [CubicFlex.psi_eq] at hψ
  have hx' : 0 ≤ x.val := by
    obtain ⟨y,hy⟩ := x.property.2
    have h := x.property.1
    rw [CubicFlex.psi_eq,←hy] at h
    have hy' : y ≠ 0 := fun a => hr (by change CubicFlex.rhs _ _ _ = 0; rw [←hy,a]; simp)
    exact nonneg_of_mul_nonneg_right (by nlinarith [sq_nonneg (3*x.val^2+W.a₄)]) (sq_pos_of_ne_zero hy')
  have hr' : 0 < shortRhs W z := pos_of_mul_pos_right
    (show 0 < 12*z*shortRhs W z from by
      change 0 < 12*z*CubicFlex.rhs W.a₄ W.a₆ z
      nlinarith [sq_nonneg (3*z^2+W.a₄)]) (by linarith)
  have hxy := (QuarticPoint.shortRhs_nonsingular_iff W z _).mpr (Real.sq_sqrt hr'.le)
  refine ⟨.some z _ hxy,Affine.Point.some_ne_zero _,shortPoint_five_zero_of_psi_zero W _ _ hxy ?_⟩
  rw [←shortPsi5Poly_eval]
  exact he

theorem real_five_card [Finite {Q : W.toAffine.Point // 5 • Q = 0}] :
    5 ≤ Nat.card {Q : W.toAffine.Point // 5 • Q = 0} := by
  obtain ⟨Q,hQ,h₅⟩ := real_five_seed W
  let U := (nsmulAddMonoidHom (α:=W.toAffine.Point) 5).ker
  let x : U := ⟨Q,h₅⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : addOrderOf x = 5 := addOrderOf_eq_prime (Subtype.ext h₅)
    (fun he => hQ (congrArg Subtype.val he))
  have hd := addOrderOf_dvd_natCard x
  rw [h] at hd
  let : Finite U := ‹Finite {Q : W.toAffine.Point // 5 • Q = 0}›
  let : Nonempty U := ⟨x⟩
  exact Nat.le_of_dvd (Nat.card_pos (α:=U)) hd

end SelmerRank.HigherSiegel
