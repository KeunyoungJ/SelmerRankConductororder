import SelmerRank.QuarticChartCoordinates
import SelmerRank.QuarticPrecision
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Analytic.Constructions

/-! Local binary quartic charts over a nontrivially normed field.
The group coordinates occur first. The normalized invariant pair is
(-I/48,-J/1728). On the three model families the determinant is
3072 * (a-b*c)⁻² times the determinant of the two-parameter map.
Both fixed substitutions are allowed in the twisted right action. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix
open scoped Classical BigOperators
namespace SelmerRank

/-! ### Scalar and coefficient derivatives -/
section
variable {F : Type} [NontriviallyNormedField F]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace F E]

def QuarticJet (x : E) (f d : E → F) : Prop :=
  ∃ L : E →L[F] F, HasStrictFDerivAt f L x ∧ ∀ u, L u = d u

namespace QuarticJet
variable {x : E} {f g D G : E → F}

theorem congr (h : QuarticJet x f D) (he : ∀ u, D u = G u) : QuarticJet x f G :=
  (funext he : D = G) ▸ h

theorem const (x : E) (a : F) : QuarticJet x (fun _ => a) (fun _ => 0) :=
  ⟨0, hasStrictFDerivAt_const a x, fun _ => rfl⟩

theorem coord {ι : Type} [Fintype ι] (x : ι → F) (i : ι) :
    QuarticJet x (fun y => y i) (fun u => u i) :=
  ⟨_,hasStrictFDerivAt_apply i x,fun _ => rfl⟩

theorem add (h : QuarticJet x f D) (k : QuarticJet x g G) :
    QuarticJet x (fun y => f y + g y) (fun u => D u + G u) := by
  obtain ⟨L,h,he⟩ := h
  obtain ⟨M,k,ke⟩ := k
  exact ⟨L+M,h.add k,fun u => congrArg₂ (· + ·) (he u) (ke u)⟩

theorem sub (h : QuarticJet x f D) (k : QuarticJet x g G) :
    QuarticJet x (fun y => f y - g y) (fun u => D u - G u) := by
  obtain ⟨L,h,he⟩ := h
  obtain ⟨M,k,ke⟩ := k
  exact ⟨L-M,h.sub k,fun u => congrArg₂ (· - ·) (he u) (ke u)⟩

theorem neg (h : QuarticJet x f D) :
    QuarticJet x (fun y => -f y) (fun u => - D u) := by
  obtain ⟨L,h,he⟩ := h
  exact ⟨-L,h.neg,fun u => congrArg Neg.neg (he u)⟩

theorem mul (h : QuarticJet x f D) (k : QuarticJet x g G) :
    QuarticJet x (fun y => f y * g y) (fun u => f x * G u + g x * D u) := by
  obtain ⟨L,h,he⟩ := h
  obtain ⟨M,k,ke⟩ := k
  refine ⟨_,h.mul k, fun u => ?_⟩
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,he,ke]

theorem pow (h : QuarticJet x f D) (n : ℕ) :
    QuarticJet x (fun y => f y ^ n) (fun u => n * f x ^ (n-1) * D u) := by
  obtain ⟨L,h,he⟩ := h
  refine ⟨_,h.pow n,fun u => ?_⟩
  simp only [_root_.smul_apply,smul_eq_mul,nsmul_eq_mul,he]

theorem inv (h : QuarticJet x f D) (ha : f x ≠ 0) :
    QuarticJet x (fun y => (f y)⁻¹) (fun u => -(f x ^ 2)⁻¹ * D u) := by
  obtain ⟨L,h,he⟩ := h
  refine ⟨_, (hasStrictDerivAt_inv ha).comp_hasStrictFDerivAt x h, fun u => ?_⟩
  simp only [_root_.smul_apply,smul_eq_mul,he]

theorem unique (h : QuarticJet x f D) (k : QuarticJet x f G) (u : E) : D u = G u := by
  obtain ⟨L,h,he⟩ := h
  obtain ⟨M,k,ke⟩ := k
  rw [←he,←ke,h.hasFDerivAt.unique k.hasFDerivAt]

end QuarticJet

def QuarticCoeffJet (x : E) (f : E → BinaryQuartic F) (D : E → Fin 5 → F) : Prop :=
  ∀ i, QuarticJet x (fun y => (f y).coeffs i) (fun u => D u i)

theorem QuarticCoeffJet.deriv {x : E} {f : E → BinaryQuartic F} {D : E → Fin 5 → F}
    (h : QuarticCoeffJet x f D) :
    ∃ L : E →L[F] (Fin 5 → F), HasStrictFDerivAt (fun y => (f y).coeffs) L x ∧ ∀ u, L u = D u := by
  unfold QuarticCoeffJet QuarticJet at h
  choose L hl he using h
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hl,fun u=>funext fun i=>he i u⟩

theorem QuarticCoeffJet.fixed {x : E} {f : E → BinaryQuartic F} {D : E → Fin 5 → F}
    (h : QuarticCoeffJet x f D) (G : Matrix (Fin 2) (Fin 2) F) :
    QuarticCoeffJet x (fun y => (f y).transform G)
      (fun u => ((BinaryQuartic.ofCoeffs (D u)).transform G).coeffs) := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  intro i
  fin_cases i <;>
    apply QuarticJet.congr
  all_goals
    first
    | intro u
      simp [BinaryQuartic.coeffs,BinaryQuartic.ofCoeffs,BinaryQuartic.transform,
        BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs]
      ring_nf
      simp
    | repeat' first | assumption | apply QuarticJet.const | apply QuarticJet.add |
        apply QuarticJet.mul

theorem QuarticCoeffJet.at_one {x : E} {f : E → BinaryQuartic F} {D : E → Fin 5 → F}
    (h : QuarticCoeffJet x f D)
    {G H : E → Matrix (Fin 2) (Fin 2) F}
    (hG : G x = 1) (hH : ∀ i j, QuarticJet x (fun y => G y i j) (fun u => H u i j)) :
    QuarticCoeffJet x (fun y => (f y).transform (G y)) (fun u i => D u i +
      (quarticLieCoordinates (H u) 0*(f x).tangentDiagonal i +
       quarticLieCoordinates (H u) 1*(f x).tangentUpper i +
       quarticLieCoordinates (H u) 2*(f x).tangentLower i)) := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have ha := hH 0 0
  have hb := hH 0 1
  have hc := hH 1 0
  have hd := hH 1 1
  have hdet := ((((ha.mul hd).sub (hb.mul hc)).inv (by simp [hG])).pow 2)
  simp only [BinaryQuartic.transform,Matrix.det_fin_two]
  intro i
  fin_cases i <;>
    apply QuarticJet.congr
  all_goals
    first
    | intro u
      norm_num [quarticLieCoordinates,hG,BinaryQuartic.substitute,BinaryQuartic.tangentDiagonal,BinaryQuartic.tangentUpper,
        BinaryQuartic.tangentLower]
      ring
    | repeat' first | assumption | apply QuarticJet.const | apply QuarticJet.add |
        apply QuarticJet.mul | apply QuarticJet.pow

theorem QuarticCoeffJet.invariants {x : E} {f : E → BinaryQuartic F} {D : E → Fin 5 → F}
    (h : QuarticCoeffJet x f D) :
    QuarticJet x (fun y => (f y).normalizedA) (fun u => dotProduct (f x).gradientA (D u)) ∧
    QuarticJet x (fun y => (f y).normalizedB) (fun u => dotProduct (f x).gradientB (D u)) := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  simp only [BinaryQuartic.normalizedA,BinaryQuartic.normalizedB,div_eq_mul_inv]
  constructor <;> apply QuarticJet.congr
  all_goals
    first
    | intro u
      simp [BinaryQuartic.gradientA,BinaryQuartic.gradientB,BinaryQuartic.gradientI,
        BinaryQuartic.gradientJ,dotProduct,Fin.sum_univ_succ]
      ring
    | repeat' first | assumption | apply QuarticJet.const | apply QuarticJet.add |
        apply QuarticJet.sub | apply QuarticJet.neg | apply QuarticJet.mul | apply QuarticJet.pow

end

/-! ### The projective differential at an arbitrary invertible chart matrix -/
section
variable {F : Type} [NontriviallyNormedField F] [CharZero F]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace F E]

theorem QuarticCoeffJet.chart {x : E} {f : E → BinaryQuartic F} {D : E → Fin 5 → F}
    (h : QuarticCoeffJet x f D)
    {a b c da db dc : E → F}
    (ha : QuarticJet x a da) (hb : QuarticJet x b db) (hc : QuarticJet x c dc)
    (hd : a x - b x*c x ≠ 0) :
    let M := fun y => quarticProjectiveChartMatrix (a y) (b y) (c y)
    let T := fun u => quarticProjectiveChartDerivative (a x) (b x) (c x) *ᵥ ![da u,db u,dc u]
    let q := (f x).transform (M x)
    QuarticCoeffJet x (fun y => (f y).transform (M y))
      (fun u i => ((BinaryQuartic.ofCoeffs (D u)).transform (M x)).coeffs i +
      (T u 0*q.tangentDiagonal i+T u 1*q.tangentUpper i+T u 2*q.tangentLower i)) := by
  intro M T q
  let G := fun y => (M x)⁻¹ * M y
  let H := fun u => (M x)⁻¹ * quarticProjectiveChartDirection ![da u, db u, dc u]
  have hdet : IsUnit (M x).det := isUnit_iff_ne_zero.mpr (by
    simpa [M,quarticProjectiveChartMatrix,Matrix.det_fin_two_of] using hd)
  have hone : G x = 1 := Matrix.nonsing_inv_mul _ hdet
  have hH (i j : Fin 2) : QuarticJet x (fun y => G y i j) (fun u => H u i j) := by
    simp only [G,H,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases j <;> apply QuarticJet.congr
    all_goals
      first
      | intro u
        simp [M,quarticProjectiveChartMatrix,quarticProjectiveChartDirection]
      | repeat' first | assumption | apply QuarticJet.const | apply QuarticJet.add | apply QuarticJet.mul
  have hh := (h.fixed (M x)).at_one hone hH
  have he (y : E) : (M x)*G y=M y := by
    rw [show G y=(M x)⁻¹*M y from rfl,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mul]
  have hT (u : E) : quarticLieCoordinates (H u)=T u :=
    quarticProjectiveChartDerivative_eq _ _ _ hd _
  simp_rw [BinaryQuartic.transform_mul,he,hT] at hh
  exact hh


omit [CharZero F] in
theorem QuarticCoeffJet.fixed_invariant {x : E} {f : E → BinaryQuartic F} {D : E → Fin 5 → F}
    (h : QuarticCoeffJet x f D) (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) (u : E) :
    let q := (f x).transform G
    let d := ((BinaryQuartic.ofCoeffs (D u)).transform G).coeffs
    dotProduct q.gradientA d=dotProduct (f x).gradientA (D u) ∧
    dotProduct q.gradientB d=dotProduct (f x).gradientB (D u) := by
  obtain ⟨ha,hb⟩ := (h.fixed G).invariants
  have he (y : E) : ((f y).transform G).normalizedA=(f y).normalizedA :=
    ((f y).normalized_transform G hG).1
  have he' (y : E) : ((f y).transform G).normalizedB=(f y).normalizedB :=
    ((f y).normalized_transform G hG).2.1
  simp_rw [he] at ha
  simp_rw [he'] at hb
  exact ⟨ha.unique h.invariants.1 u,hb.unique h.invariants.2 u⟩

theorem quarticProjectiveChart_hasStrictFDerivAt (f : BinaryQuartic F) (x : Fin 3 → F)
    (hd : x 0 - x 1*x 2 ≠ 0) :
    let M := fun y : Fin 3 → F => quarticProjectiveChartMatrix (y 0) (y 1) (y 2)
    let q := f.transform (M x)
    ∃ L : (Fin 3 → F) →L[F] (Fin 5 → F),
      HasStrictFDerivAt (fun y => (f.transform (M y)).coeffs) L x ∧
        ∀ u i, let t := quarticProjectiveChartDerivative (x 0) (x 1) (x 2) *ᵥ u
               L u i = t 0*q.tangentDiagonal i+t 1*q.tangentUpper i+t 2*q.tangentLower i := by
  intro M q
  have h : QuarticCoeffJet x (fun _ => f) (fun _ _ => 0) := fun _=>QuarticJet.const x _
  obtain ⟨L,hL,hL'⟩ := (h.chart (QuarticJet.coord x 0)
    (QuarticJet.coord x 1) (QuarticJet.coord x 2) hd).deriv
  refine ⟨L,hL,fun u i=>?_⟩
  have hz (G : Matrix (Fin 2) (Fin 2) F) :
      ((BinaryQuartic.ofCoeffs (fun _ => (0:F))).transform G).coeffs i=0 := by
    fin_cases i <;> simp [BinaryQuartic.ofCoeffs,BinaryQuartic.transform,BinaryQuartic.coeffs,
      BinaryQuartic.scaleCoeffs,BinaryQuartic.substitute]
  have hu : ![u 0,u 1,u 2] = u := by funext j; fin_cases j <;> rfl
  simp only [hL',hz,zero_add,hu,q,M]

abbrev QuarticChartAxis := Fin 3 ⊕ Fin 2

def quarticChartGroupPart (x : QuarticChartAxis → F) : Matrix (Fin 2) (Fin 2) F :=
  quarticProjectiveChartMatrix (x (.inl 0)) (x (.inl 1)) (x (.inl 2))

def quarticChartDen (x : QuarticChartAxis → F) : F :=
  x (.inl 0) - x (.inl 1)*x (.inl 2)

def quarticChartApply (f : (QuarticChartAxis → F) → BinaryQuartic F)
    (x : QuarticChartAxis → F) : QuarticChartAxis → F :=
  ((f x).transform (quarticChartGroupPart x)).coeffs ∘ quarticChartAugmentIndex

omit [CharZero F] in
theorem quarticAugmentedChartDerivative_mulVec (q : BinaryQuartic F)
    (a b c : F) (u v : Fin 5 → F) (w : QuarticChartAxis → F) (i : QuarticChartAxis) :
    let t := quarticProjectiveChartDerivative a b c *ᵥ ![w (.inl 0), w (.inl 1), w (.inl 2)]
    let j := quarticChartAugmentIndex i
    (quarticAugmentedChartDerivative q a b c u v *ᵥ w) i =
      (u j * w (.inr 0) + v j * w (.inr 1)) +
      (t 0*q.tangentDiagonal j + t 1*q.tangentUpper j + t 2*q.tangentLower j) := by
  intro t j
  have hw : (w ∘ Sum.inl) = ![w (.inl 0), w (.inl 1), w (.inl 2)] := by
    funext k
    fin_cases k <;> rfl
  rw [quarticAugmentedChartDerivative,← Matrix.mulVec_mulVec,Matrix.fromBlocks_mulVec,hw,
      zero_mulVec,zero_mulVec,one_mulVec,zero_add,add_zero]
  change (∑ k : Fin 3 ⊕ Fin 2, (q.augmentedTangent u v) j (quarticChartAugmentIndex k) *
      (t ⊕ᵥ (w ∘ Sum.inr)) k) = _
  rw [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two]
  change q.tangentDiagonal j*t 0 + q.tangentUpper j*t 1 + q.tangentLower j*t 2 +
     (u j*w (.inr 0)+v j*w (.inr 1)) = _
  ring

end

/-! ### Strict derivatives of the three chart families -/
section
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def quarticSectionTangent (u v : Fin 5 → F) (w : QuarticChartAxis → F) (i : Fin 5) : F :=
  u i * w (.inr 0) + v i * w (.inr 1)

def quarticSectionJac (q : BinaryQuartic F) (u v : Fin 5 → F) : F :=
  dotProduct q.gradientA u * dotProduct q.gradientB v -
    dotProduct q.gradientA v * dotProduct q.gradientB u

def quarticDirectionTransform (u : Fin 5 → F) (G : Matrix (Fin 2) (Fin 2) F) : Fin 5 → F :=
  ((BinaryQuartic.ofCoeffs u).transform G).coeffs

omit [CharZero F] in
theorem quarticSectionTangent_transform (u v : Fin 5 → F) (G : Matrix (Fin 2) (Fin 2) F)
    (w : QuarticChartAxis → F) :
    quarticDirectionTransform (quarticSectionTangent u v w) G =
    quarticSectionTangent (quarticDirectionTransform u G) (quarticDirectionTransform v G) w := by
  funext i
  fin_cases i <;> simp [quarticDirectionTransform,quarticSectionTangent,BinaryQuartic.coeffs,
    BinaryQuartic.ofCoeffs,BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs] <;> ring

variable {x : QuarticChartAxis → F} {f : (QuarticChartAxis → F) → BinaryQuartic F} {u v : Fin 5 → F}

omit [CharZero F] in
theorem QuarticCoeffJet.fixed_section (h : QuarticCoeffJet x f (quarticSectionTangent u v))
    (G : Matrix (Fin 2) (Fin 2) F) :
    QuarticCoeffJet x (fun y => (f y).transform G)
      (quarticSectionTangent (quarticDirectionTransform u G) (quarticDirectionTransform v G)) := by
  have hh := h.fixed G
  change QuarticCoeffJet _ _ (fun w => quarticDirectionTransform (quarticSectionTangent u v w) G) at hh
  simp_rw [quarticSectionTangent_transform] at hh
  exact hh

omit [CharZero F] in
theorem QuarticCoeffJet.fixed_section_jac (h : QuarticCoeffJet x f (quarticSectionTangent u v))
    (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) :
    quarticSectionJac ((f x).transform G) (quarticDirectionTransform u G) (quarticDirectionTransform v G) =
      quarticSectionJac (f x) u v := by
  have h₀ : quarticSectionTangent u v (Pi.single (.inr 0) 1)=u := by
    funext i
    simp [quarticSectionTangent]
  have h₁ : quarticSectionTangent u v (Pi.single (.inr 1) 1)=v := by
    funext i
    simp [quarticSectionTangent]
  have hu := h.fixed_invariant G hG (Pi.single (.inr 0) 1)
  have hv := h.fixed_invariant G hG (Pi.single (.inr 1) 1)
  simp only [h₀] at hu
  simp only [h₁] at hv
  rw [quarticSectionJac,quarticSectionJac,quarticDirectionTransform,quarticDirectionTransform,hu.1,hu.2,hv.1,hv.2]

theorem QuarticCoeffJet.chart_deriv (h : QuarticCoeffJet x f (quarticSectionTangent u v))
    (hd : quarticChartDen x ≠ 0) :
    ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (quarticChartApply f) L x ∧
      L.det = 3072 * (quarticChartDen x)⁻¹^2 * quarticSectionJac (f x) u v := by
  let G := quarticChartGroupPart x
  let q := (f x).transform G
  let U := quarticDirectionTransform u G
  let V := quarticDirectionTransform v G
  let T := quarticAugmentedChartDerivative q (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) U V
  have hh := h.chart (QuarticJet.coord x (.inl 0))
    (QuarticJet.coord x (.inl 1)) (QuarticJet.coord x (.inl 2)) hd
  have hJ (i : QuarticChartAxis) : QuarticJet x (fun y => quarticChartApply f y i)
      (fun w=> (T *ᵥ w) i) := by
    apply QuarticJet.congr (hh (quarticChartAugmentIndex i))
    intro w
    rw [show (T *ᵥ w) i = _ from quarticAugmentedChartDerivative_mulVec q _ _ _ U V w i]
    have hE := congrFun (quarticSectionTangent_transform u v G w) (quarticChartAugmentIndex i)
    exact congrArg (fun a => a + _) hE
  unfold QuarticJet at hJ
  choose L hL he using hJ
  let m := ContinuousLinearMap.pi L
  have hm : LinearMap.toMatrix' m.toLinearMap = T := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change L i (Pi.single j 1) = _
    simp [he,Matrix.mulVec_single]
  have hG : G.det ≠ 0 := by
    simpa [G,quarticChartGroupPart,quarticProjectiveChartMatrix,Matrix.det_fin_two_of,
      quarticChartDen] using hd
  refine ⟨m,hasStrictFDerivAt_pi.mpr hL,?_⟩
  change LinearMap.det m.toLinearMap = _
  rw [←LinearMap.det_toMatrix',hm]
  have hdet := quarticAugmentedChartDerivative_det q (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) hd U V
  exact hdet.trans (congrArg (fun a => 3072 * (quarticChartDen x)⁻¹^2 * a)
    (h.fixed_section_jac G hG))

theorem QuarticCoeffJet.fixed_chart_deriv (h : QuarticCoeffJet x f (quarticSectionTangent u v))
    (hd : quarticChartDen x ≠ 0) (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) :
    ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (quarticChartApply (fun y => (f y).transform G)) L x ∧
      L.det = 3072 * (quarticChartDen x)⁻¹^2 * quarticSectionJac (f x) u v := by
  obtain ⟨L,hL,he⟩ := (h.fixed_section G).chart_deriv hd
  rw [h.fixed_section_jac G hG] at he
  exact ⟨L,hL,he⟩

def quarticTrivialChartSection (x : QuarticChartAxis → F) : BinaryQuartic F :=
  trivialQuartic (x (.inr 0)) (x (.inr 1))

def quarticPointYChartSection (r : F) (x : QuarticChartAxis → F) : BinaryQuartic F :=
  pointQuartic (x (.inr 0)) r (x (.inr 1))

def quarticPointXChartSection (x : QuarticChartAxis → F) : BinaryQuartic F :=
  pointQuartic (x (.inr 0)) (x (.inr 1)) 0

omit [CharZero F] in
theorem quarticTrivialChartSection_jet (x : QuarticChartAxis → F) :
    QuarticCoeffJet x quarticTrivialChartSection
      (quarticSectionTangent ![0,0,0,4,0] ![0,0,0,0,4]) := by
  intro i
  fin_cases i <;> apply QuarticJet.congr
  all_goals
    first
    | intro w
      simp [quarticSectionTangent]
    | repeat' first | apply QuarticJet.const | apply QuarticJet.coord | apply QuarticJet.mul

omit [CharZero F] in
theorem quarticPointYChartSection_jet (r : F) (x : QuarticChartAxis → F) :
    QuarticCoeffJet x (quarticPointYChartSection r)
      (quarticSectionTangent ![0,0,0,0,-4] ![0,0,0,8,0]) := by
  intro i
  fin_cases i <;> apply QuarticJet.congr
  all_goals
    first
    | intro w
      simp [quarticSectionTangent]
    | repeat' first | apply QuarticJet.const | apply QuarticJet.coord | apply QuarticJet.mul |
        apply QuarticJet.sub

omit [CharZero F] in
theorem quarticPointXChartSection_jet (x : QuarticChartAxis → F) :
    QuarticCoeffJet x quarticPointXChartSection
      (quarticSectionTangent ![0,0,0,0,-4] ![0,0,-6,0,-6*x (.inr 1)]) := by
  intro i
  fin_cases i <;> apply QuarticJet.congr
  all_goals
    first
    | intro w
      simp [quarticSectionTangent]
    | repeat' first | apply QuarticJet.const | apply QuarticJet.coord | apply QuarticJet.mul |
        apply QuarticJet.sub | apply QuarticJet.pow
  ring

theorem quarticTrivialChart_hasStrictFDerivAt (x : QuarticChartAxis → F)
    (hd : quarticChartDen x ≠ 0) (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) :
    ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (quarticChartApply (fun y => (quarticTrivialChartSection y).transform G)) L x ∧
      L.det = 3072 * (quarticChartDen x)⁻¹^2 := by
  obtain ⟨L,hL,he⟩ := (quarticTrivialChartSection_jet x).fixed_chart_deriv hd G hG
  have h : quarticSectionJac (quarticTrivialChartSection x) ![0,0,0,4,0] ![0,0,0,0,4]=1 :=
    quarticTrivialSection_invariantJacobian _ _
  rw [h,mul_one] at he
  exact ⟨L,hL,he⟩

theorem quarticPointYChart_hasStrictFDerivAt (r : F) (x : QuarticChartAxis → F)
    (hd : quarticChartDen x ≠ 0) (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) :
    ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (quarticChartApply (fun y => (quarticPointYChartSection r y).transform G)) L x ∧
      L.det = 3072 * (quarticChartDen x)⁻¹^2 * (2*x (.inr 1)) := by
  obtain ⟨L,hL,he⟩ := (quarticPointYChartSection_jet r x).fixed_chart_deriv hd G hG
  have h : quarticSectionJac (quarticPointYChartSection r x) ![0,0,0,0,-4] ![0,0,0,8,0]=2*x (.inr 1) :=
    quarticPointYSection_invariantJacobian _ _ _
  rw [h] at he
  exact ⟨L,hL,he⟩

theorem quarticPointXChart_hasStrictFDerivAt (x : QuarticChartAxis → F)
    (hd : quarticChartDen x ≠ 0) (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) :
    ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (quarticChartApply (fun y => (quarticPointXChartSection y).transform G)) L x ∧
      L.det = 3072 * (quarticChartDen x)⁻¹^2 * (-(3*x (.inr 1)^2+x (.inr 0))) := by
  obtain ⟨L,hL,he⟩ := (quarticPointXChartSection_jet x).fixed_chart_deriv hd G hG
  have h : quarticSectionJac (quarticPointXChartSection x)
      ![0,0,0,0,-4] ![0,0,-6,0,-6*x (.inr 1)] = -(3*x (.inr 1)^2+x (.inr 0)) :=
    quarticPointXSection_invariantJacobian _ _
  rw [h] at he
  exact ⟨L,hL,he⟩

end

/-! ### Determinant of the fixed twisted substitution -/
section
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def quarticTransformMatrix (G : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 5) (Fin 5) F :=
  fun i j => quarticDirectionTransform (Pi.single j 1) G i

omit [CharZero F] in
theorem quarticTransformMatrix_mulVec (G : Matrix (Fin 2) (Fin 2) F) (w : Fin 5 → F) :
    quarticTransformMatrix G *ᵥ w=quarticDirectionTransform w G := by
  funext i
  fin_cases i <;>
    simp [quarticTransformMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      quarticDirectionTransform,BinaryQuartic.coeffs,BinaryQuartic.ofCoeffs,
      BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs] <;> ring

theorem quarticTransformMatrix_mul (G H : Matrix (Fin 2) (Fin 2) F) :
    quarticTransformMatrix (G*H) = quarticTransformMatrix H * quarticTransformMatrix G := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,quarticTransformMatrix_mulVec,quarticTransformMatrix_mulVec,
    quarticTransformMatrix_mulVec]
  simp only [quarticDirectionTransform,BinaryQuartic.ofCoeffs_coeffs,BinaryQuartic.transform_mul]

omit [CharZero F] in
theorem quarticTransformMatrix_det_of_lower (G : Matrix (Fin 2) (Fin 2) F) (h : G 0 1=0)
    (hd : G.det ≠ 0) : (quarticTransformMatrix G).det = 1 := by
  have ht : (quarticTransformMatrix G).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    fin_cases i <;> fin_cases j <;>
      simp [quarticTransformMatrix,quarticDirectionTransform,BinaryQuartic.coeffs,
        BinaryQuartic.ofCoeffs,BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,h] at hij ⊢
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [quarticTransformMatrix,Fin.prod_univ_succ,quarticDirectionTransform,BinaryQuartic.coeffs,
    BinaryQuartic.ofCoeffs,BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,h]
  have hdet : G.det = G 0 0 * G 1 1 := by rw [Matrix.det_fin_two,h,zero_mul,sub_zero]
  rw [hdet] at hd ⊢
  obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hd
  field_simp

omit [CharZero F] in
theorem quarticTransformMatrix_det_of_upper (G : Matrix (Fin 2) (Fin 2) F) (h : G 1 0=0)
    (hd : G.det ≠ 0) : (quarticTransformMatrix G).det = 1 := by
  have ht : (quarticTransformMatrix G).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;>
      simp [quarticTransformMatrix,quarticDirectionTransform,BinaryQuartic.coeffs,
        BinaryQuartic.ofCoeffs,BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,h] at hij ⊢
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [quarticTransformMatrix,Fin.prod_univ_succ,quarticDirectionTransform,BinaryQuartic.coeffs,
    BinaryQuartic.ofCoeffs,BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,h]
  have hdet : G.det = G 0 0 * G 1 1 := by rw [Matrix.det_fin_two,h,mul_zero,sub_zero]
  rw [hdet] at hd ⊢
  obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hd
  field_simp

theorem quarticTransformMatrix_det (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) :
    (quarticTransformMatrix G).det = 1 := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun g => (quarticTransformMatrix g).det = 1) G hG ?_ ?_ ?_
  · intro d hd
    exact quarticTransformMatrix_det_of_lower _ (by simp) hd
  · intro t
    have ht : t.toMatrix.det ≠ 0 := by simp
    obtain ⟨i,j,hij,c⟩ := t
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact quarticTransformMatrix_det_of_upper _ (by simp [Matrix.transvection]) ht
    · exact quarticTransformMatrix_det_of_lower _ (by simp [Matrix.transvection]) ht
    · exact False.elim (hij rfl)
  · intro A B _ _ hA hB
    rw [quarticTransformMatrix_mul,Matrix.det_mul,hA,hB,mul_one]

end

/-! ### Postcomposition with an arbitrary fixed projective element -/
section
variable {F : Type} [NontriviallyNormedField F] [CharZero F]

def quarticTransformAxisMap (G : Matrix (Fin 2) (Fin 2) F) :
    (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F) :=
  let T := (quarticTransformMatrix G).submatrix quarticChartAugmentIndex quarticChartAugmentIndex
  ⟨T.toLin',by
    change Continuous (fun y => T *ᵥ y)
    unfold Matrix.mulVec dotProduct
    fun_prop⟩

omit [CharZero F] in
theorem quarticTransformAxisMap_apply (G : Matrix (Fin 2) (Fin 2) F) (q : BinaryQuartic F) :
    quarticTransformAxisMap G (q.coeffs ∘ quarticChartAugmentIndex) =
      (q.transform G).coeffs ∘ quarticChartAugmentIndex := by
  have h := quarticTransformMatrix_mulVec G q.coeffs
  rw [quarticDirectionTransform,BinaryQuartic.ofCoeffs_coeffs] at h
  rw [←h]
  funext i
  exact Fintype.sum_equiv quarticChartAugmentIndex
    (fun j => quarticTransformMatrix G (quarticChartAugmentIndex i) (quarticChartAugmentIndex j) *
      q.coeffs (quarticChartAugmentIndex j))
    (fun j => quarticTransformMatrix G (quarticChartAugmentIndex i) j * q.coeffs j)
    (fun _ => rfl)

theorem quarticTransformAxisMap_det (G : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) :
    (quarticTransformAxisMap G).det = 1 := by
  change LinearMap.det ((quarticTransformMatrix G).submatrix quarticChartAugmentIndex
    quarticChartAugmentIndex).toLin' = 1
  rw [LinearMap.det_toLin',Matrix.det_submatrix_equiv_self,quarticTransformMatrix_det G hG]

def quarticFullChartApply (f : (QuarticChartAxis → F) → BinaryQuartic F)
    (H : Matrix (Fin 2) (Fin 2) F) (x : QuarticChartAxis → F) : QuarticChartAxis → F :=
  ((f x).transform (quarticChartGroupPart x * H)).coeffs ∘ quarticChartAugmentIndex

theorem quarticFullChart_hasStrictFDerivAt {x : QuarticChartAxis → F} {δ : F}
    {f : (QuarticChartAxis → F) → BinaryQuartic F}
    (h : ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (quarticChartApply f) L x ∧ L.det=δ)
    (H : Matrix (Fin 2) (Fin 2) F) (hH : H.det ≠ 0) :
    ∃ L : (QuarticChartAxis → F) →L[F] (QuarticChartAxis → F),
      HasStrictFDerivAt (quarticFullChartApply f H) L x ∧ L.det=δ := by
  obtain ⟨L,hL,he⟩ := h
  refine ⟨(quarticTransformAxisMap H).comp L,?_,?_⟩
  · have hh := ((quarticTransformAxisMap H).hasStrictFDerivAt).comp x hL
    simp only [quarticChartApply,quarticTransformAxisMap_apply,BinaryQuartic.transform_mul] at hh
    exact hh
  · change LinearMap.det ((quarticTransformAxisMap H).toLinearMap.comp L.toLinearMap) = _
    rw [LinearMap.det_comp]
    exact (congrArg₂ (· * ·) (quarticTransformAxisMap_det H hH) he).trans (one_mul _)

end

/-! ### Analyticity and the two-parameter invariant maps -/
section
variable {F : Type} [NontriviallyNormedField F]

@[local fun_prop]
theorem quarticCoord_analyticAt {ι : Type} [Fintype ι] (x : ι → F) (i : ι) :
    AnalyticAt F (fun y : ι → F => y i) x :=
  (ContinuousLinearMap.proj i : (ι → F) →L[F] F).analyticAt x

theorem quarticTransform_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
    {x : E} {f : E → BinaryQuartic F} {G : E → Matrix (Fin 2) (Fin 2) F}
    (hf : ∀ i, AnalyticAt F (fun y => (f y).coeffs i) x)
    (hG : ∀ i j, AnalyticAt F (fun y => G y i j) x)
    (hd : (G x).det ≠ 0) (i : Fin 5) :
    AnalyticAt F (fun y => ((f y).transform (G y)).coeffs i) x := by
  have h₀ : AnalyticAt F (fun y => (f y).a₀) x := hf 0
  have h₁ : AnalyticAt F (fun y => (f y).a₁) x := hf 1
  have h₂ : AnalyticAt F (fun y => (f y).a₂) x := hf 2
  have h₃ : AnalyticAt F (fun y => (f y).a₃) x := hf 3
  have h₄ : AnalyticAt F (fun y => (f y).a₄) x := hf 4
  have ha := hG 0 0
  have hb := hG 0 1
  have hc := hG 1 0
  have he := hG 1 1
  have ht : AnalyticAt F (fun y => (G y).det) x := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have hw : AnalyticAt F (fun y => (G y).det⁻¹^2) x := by fun_prop
  fin_cases i <;>
    simp [BinaryQuartic.transform,BinaryQuartic.coeffs,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,-inv_pow] <;>
    fun_prop

theorem quarticFullChart_analyticAt {x : QuarticChartAxis → F}
    {f : (QuarticChartAxis → F) → BinaryQuartic F}
    (hf : ∀ i,AnalyticAt F (fun y => (f y).coeffs i) x)
    (hd : quarticChartDen x ≠ 0)
    (G H : Matrix (Fin 2) (Fin 2) F) (hG : G.det ≠ 0) (hH : H.det ≠ 0) :
    AnalyticAt F (quarticFullChartApply (fun y => (f y).transform G) H) x := by
  have hs := quarticTransform_analyticAt (G := fun _=> G) hf (fun _ _ => analyticAt_const) hG
  have hm (i j : Fin 2) : AnalyticAt F (fun y => (quarticChartGroupPart y * H) i j) x := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,quarticChartGroupPart,quarticProjectiveChartMatrix] <;>
      fun_prop
  have hd' : (quarticChartGroupPart x * H).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (by simpa [quarticChartGroupPart,quarticProjectiveChartMatrix,
      Matrix.det_fin_two_of,quarticChartDen] using hd) hH
  exact AnalyticAt.pi (fun i=>quarticTransform_analyticAt hs hm hd' (quarticChartAugmentIndex i))

theorem quarticTrivialChartSection_analyticAt (x : QuarticChartAxis → F) (i : Fin 5) :
    AnalyticAt F (fun y => (quarticTrivialChartSection y).coeffs i) x := by
  fin_cases i <;> simp [quarticTrivialChartSection,trivialQuartic,BinaryQuartic.coeffs] <;> fun_prop

theorem quarticPointYChartSection_analyticAt (r : F) (x : QuarticChartAxis → F) (i : Fin 5) :
    AnalyticAt F (fun y => (quarticPointYChartSection r y).coeffs i) x := by
  fin_cases i <;> simp [quarticPointYChartSection,pointQuartic,BinaryQuartic.coeffs] <;> fun_prop

theorem quarticPointXChartSection_analyticAt (x : QuarticChartAxis → F) (i : Fin 5) :
    AnalyticAt F (fun y => (quarticPointXChartSection y).coeffs i) x := by
  fin_cases i <;> simp [quarticPointXChartSection,pointQuartic,BinaryQuartic.coeffs] <;> fun_prop

def quarticTrivialParameterMap (s : Fin 2 → F) : Fin 2 → F := s

def quarticPointYParameterMap (r : F) (s : Fin 2 → F) : Fin 2 → F :=
  ![s 0,(s 1)^2-r^3-s 0*r]

def quarticPointXParameterMap (s : Fin 2 → F) : Fin 2 → F :=
  ![s 0,-(s 1)^3-s 0*s 1]

theorem quarticPointYParameterMap_analyticAt (r : F) (s : Fin 2 → F) :
    AnalyticAt F (quarticPointYParameterMap r) s := by
  refine AnalyticAt.pi (f := fun i t => quarticPointYParameterMap r t i) ?_
  intro i
  fin_cases i <;> simp [quarticPointYParameterMap] <;> fun_prop

theorem quarticPointXParameterMap_analyticAt (s : Fin 2 → F) :
    AnalyticAt F quarticPointXParameterMap s := by
  refine AnalyticAt.pi (f := fun i t => quarticPointXParameterMap t i) ?_
  intro i
  fin_cases i <;> simp [quarticPointXParameterMap] <;> fun_prop

theorem quarticParameterMap_hasStrictFDerivAt {s : Fin 2 → F} {p d : (Fin 2 → F) → F}
    (h : QuarticJet s p d) :
    ∃ L : (Fin 2 → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt (fun t => ![t 0, p t]) L s ∧ L.det = d (Pi.single 1 1) := by
  obtain ⟨k,hk,he⟩ := h
  let c : (Fin 2 → F) →L[F] F := ContinuousLinearMap.proj 0
  let L := ContinuousLinearMap.pi ![c,k]
  refine ⟨L,?_,?_⟩
  · rw [hasStrictFDerivAt_pi']
    intro i
    fin_cases i
    · exact hasStrictFDerivAt_apply 0 s
    · exact hk
  · change LinearMap.det L.toLinearMap = _
    rw [←LinearMap.det_toMatrix',Matrix.det_fin_two]
    change (Pi.single 0 1 : Fin 2 → F) 0*k (Pi.single 1 1) -
      (Pi.single 1 1 : Fin 2 → F) 0 * k (Pi.single 0 1) = _
    simp [he]

theorem quarticPointYParameterMap_hasStrictFDerivAt (r : F) (s : Fin 2 → F) :
    ∃ L : (Fin 2 → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt (quarticPointYParameterMap r) L s ∧ L.det = 2*s 1 := by
  have h := (((QuarticJet.coord s 1).pow 2).sub (QuarticJet.const s (r^3))).sub
    ((QuarticJet.coord s 0).mul (QuarticJet.const s r))
  obtain ⟨L,hL,he⟩ := quarticParameterMap_hasStrictFDerivAt h
  exact ⟨L,hL,by simpa using he⟩

theorem quarticPointXParameterMap_hasStrictFDerivAt (s : Fin 2 → F) :
    ∃ L : (Fin 2 → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt quarticPointXParameterMap L s ∧ L.det = -(3*(s 1)^2+s 0) := by
  have h := ((QuarticJet.coord s 1).pow 3).neg.sub
    ((QuarticJet.coord s 0).mul (QuarticJet.coord s 1))
  obtain ⟨L,hL,he⟩ := quarticParameterMap_hasStrictFDerivAt h
  refine ⟨L,hL,he.trans ?_⟩
  simp
  ring

theorem quarticTrivialParameterMap_hasStrictFDerivAt (s : Fin 2 → F) :
    ∃ L : (Fin 2 → F) →L[F] (Fin 2 → F),
      HasStrictFDerivAt quarticTrivialParameterMap L s ∧ L.det = 1 := by
  refine ⟨ContinuousLinearMap.id F _,hasStrictFDerivAt_id s,?_⟩
  exact LinearMap.det_id

theorem quarticTrivialParameterMap_analyticAt (s : Fin 2 → F) :
    AnalyticAt F quarticTrivialParameterMap s := analyticAt_id

variable [CharZero F]

def quarticNormalizedInvariantPair (q : BinaryQuartic F) : Fin 2 → F :=
  ![q.normalizedA,q.normalizedB]

omit [CharZero F] in
theorem quarticNormalizedInvariantPair_transform (q : BinaryQuartic F)
    (G : Matrix (Fin 2) (Fin 2) F) (hg : G.det ≠ 0) :
    quarticNormalizedInvariantPair (q.transform G)=quarticNormalizedInvariantPair q := by
  rw [quarticNormalizedInvariantPair,quarticNormalizedInvariantPair,(q.normalized_transform G hg).1,
    (q.normalized_transform G hg).2.1]

theorem quarticTrivialChartSection_parameters (x : QuarticChartAxis → F) :
    quarticNormalizedInvariantPair (quarticTrivialChartSection x) =
      quarticTrivialParameterMap (x ∘ Sum.inr) := by
  have h := trivialQuartic_invariants (x (.inr 0)) (x (.inr 1))
  funext i
  fin_cases i <;> simp [quarticTrivialChartSection,quarticNormalizedInvariantPair,quarticTrivialParameterMap,
    BinaryQuartic.normalizedA,BinaryQuartic.normalizedB,h.1,h.2]

theorem quarticPointYChartSection_parameters (r : F) (x : QuarticChartAxis → F) :
    quarticNormalizedInvariantPair (quarticPointYChartSection r x) =
      quarticPointYParameterMap r (x ∘ Sum.inr) := by
  have h := pointQuartic_invariants (x (.inr 0)) (x (.inr 1)^2-r^3-x (.inr 0)*r) r (x (.inr 1)) (by ring)
  funext i
  fin_cases i <;> simp [quarticPointYChartSection,quarticNormalizedInvariantPair,quarticPointYParameterMap,
    BinaryQuartic.normalizedA,BinaryQuartic.normalizedB,h.1,h.2]

theorem quarticPointXChartSection_parameters (x : QuarticChartAxis → F) :
    quarticNormalizedInvariantPair (quarticPointXChartSection x) =
      quarticPointXParameterMap (x ∘ Sum.inr) := by
  have h := pointQuartic_invariants (x (.inr 0)) (-(x (.inr 1))^3-x (.inr 0)*x (.inr 1))
    (x (.inr 1)) 0 (by ring)
  funext i
  fin_cases i <;> simp [quarticPointXChartSection,quarticNormalizedInvariantPair,quarticPointXParameterMap,
    BinaryQuartic.normalizedA,BinaryQuartic.normalizedB,h.1,h.2]

end

end SelmerRank
