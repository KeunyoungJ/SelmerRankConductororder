import SelmerRank.CubicSLChart
import SelmerRank.SLChartIndependence
import SelmerRank.RegularPolynomialImage
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

/-- The actual ternary cubic section x³ + A xz² + B z³ − y²z. -/
def cubicWeierstrassCoordinates (A B : R) : Fin 10→R :=
  ![1,0,0,0,0,A,0,-1,0,B]

/-- The infinitesimal substitution action on the Weierstrass section,
in the existing ten-coefficient order. -/
def cubicWeierstrassTangent (A B : R) (M : Matrix (Fin 3) (Fin 3) R) : Fin 10→R :=
  ![3*M 0 0,3*M 0 1,3*M 0 2+2*A*M 2 0,-M 2 0,
    -2*M 1 0+2*A*M 2 1,A*M 0 0+2*A*M 2 2+3*B*M 2 0,
    -M 2 1,-(2*M 1 1+M 2 2),A*M 0 1-2*M 1 2+3*B*M 2 1,
    A*M 0 2+3*B*M 2 2]

/-- Verify the coordinate table by the polynomial derivation
corresponding to first-order matrix substitution. -/
theorem cubicWeierstrassTangent_polynomial (A B : R) (M : Matrix (Fin 3) (Fin 3) R) :
    ternaryCubicOfCoeffs (cubicWeierstrassTangent A B M) =
      ∑ i : Fin 3,pderiv i (ternaryCubicOfCoeffs (cubicWeierstrassCoordinates A B))*
        (∑ j : Fin 3,C (M i j)*X j) := by
  simp [cubicWeierstrassTangent,ternaryCubicOfCoeffs,cubicWeierstrassCoordinates,
    Fin.sum_univ_three,pderiv_X,Pi.single_apply,map_add,map_mul,map_neg]
  simp only [map_ofNat]
  ring

/-- The eight output coordinates needed to recover the matrix
direction from its trace and the derivative. -/
def cubicWeierstrassProjection : Fin 8→Fin 10 := ![0,1,2,3,4,6,7,8]

/-- At every point of the Weierstrass section, the infinitesimal
trace-zero matrix action has zero kernel away from two and three. -/
theorem cubicWeierstrassTangent_projection_injective {k : Type} [Field k] (h₂ : (2:k)≠0) (h₃ : (3:k)≠0)
    (A B : k) {M : Matrix (Fin 3) (Fin 3) k} (htr : M.trace=0)
    (h : ∀ i : Fin 8,cubicWeierstrassTangent A B M (cubicWeierstrassProjection i)=0) : M=0 := by
  have h00 : M 0 0=0 := (mul_eq_zero.mp (h 0)).resolve_left h₃
  have h01 : M 0 1=0 := (mul_eq_zero.mp (h 1)).resolve_left h₃
  have h20 : M 2 0=0 := neg_eq_zero.mp (h 3)
  have h21 : M 2 1=0 := neg_eq_zero.mp (h 5)
  have h02 : M 0 2=0 := by
    have hh : 3*M 0 2+2*A*M 2 0=0 := h 2
    rw [h20,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left h₃
  have h10 : M 1 0=0 := by
    have hh : -2*M 1 0+2*A*M 2 1=0 := h 4
    rw [h21,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr h₂)
  have h12 : M 1 2=0 := by
    have hh : A*M 0 1-2*M 1 2+3*B*M 2 1=0 := h 7
    rw [h01,h21,mul_zero,mul_zero,add_zero,zero_sub] at hh
    exact (mul_eq_zero.mp (neg_eq_zero.mp hh)).resolve_left h₂
  have hdiag : 2*M 1 1+M 2 2=0 := neg_eq_zero.mp (h 6)
  have htrace : M 0 0+M 1 1+M 2 2=0 := by simpa only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply] using htr
  have h11 : M 1 1=0 := by linear_combination hdiag-htrace+h00
  have h22 : M 2 2=0 := by linear_combination htrace-h00-h11
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12 | exact h20 | exact h21 | exact h22


theorem cubicWeierstrassTangent_injective {k : Type} [Field k] (h₂ : (2:k)≠0) (h₃ : (3:k)≠0)
    (A B : k) {M : Matrix (Fin 3) (Fin 3) k} (htr : M.trace=0)
    (ht : cubicWeierstrassTangent A B M=0) : M=0 :=
  cubicWeierstrassTangent_projection_injective h₂ h₃ A B htr (fun i=>congrFun ht (cubicWeierstrassProjection i))

section Dual
open TrivSqZeroExt

/-- The evaluation into dual numbers at the coordinate line gives
the actual partial derivative at the origin. -/
theorem pderiv_zero_eq_dual {ι : Type} (p : MvPolynomial ι R) (i : ι) :
    let e := MvPolynomial.eval₂ (TrivSqZeroExt.inlHom R R)
      (fun j : ι=>if j=i then (TrivSqZeroExt.inr (1:R) : TrivSqZeroExt R R) else 0) p
    e.fst=eval (fun _=>0) p ∧ e.snd=eval (fun _=>0) (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [TrivSqZeroExt.inlHom]
  | add p q hp hq =>
    dsimp at hp hq ⊢
    simp [hp.1,hp.2,hq.1,hq.2]
  | mul_X p j hp =>
    dsimp at hp ⊢
    by_cases hj : j=i
    · subst j
      simp [pderiv_X,hp.1,hp.2,smul_eq_mul]
    · simp [pderiv_X,hj,smul_eq_mul]

/-- Apply a ring homomorphism to both components of a dual number. -/
def dualRingMap {S : Type} [CommRing S] (φ : R→+*S) :
    TrivSqZeroExt R R→+*TrivSqZeroExt S S where
  toFun x := ⟨φ x.fst,φ x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    ext
    · exact map_add φ _ _
    · exact map_add φ _ _
  map_mul' x y := by
    ext
    · exact map_mul φ _ _
    · change φ (x.fst*y.snd+x.snd*y.fst)=φ x.fst*φ y.snd+φ x.snd*φ y.fst
      simp

@[simp] theorem dualRingMap_fst {S : Type} [CommRing S] (φ : R→+*S) (x : TrivSqZeroExt R R) :
    (dualRingMap φ x).fst=φ x.fst := rfl

@[simp] theorem dualRingMap_snd {S : Type} [CommRing S] (φ : R→+*S) (x : TrivSqZeroExt R R) :
    (dualRingMap φ x).snd=φ x.snd := rfl

/-- Coefficient extraction commutes with the infinitesimal component
of a polynomial when it is evaluated at the lifted variables. -/
theorem dualPolynomial_snd_coeff {ι : Type}
    (p : MvPolynomial ι (TrivSqZeroExt R R)) (d : ι→₀ℕ) :
    ((eval₂ (dualRingMap (MvPolynomial.C : R→+*MvPolynomial ι R))
      (fun i=>TrivSqZeroExt.inl (X i)) p).snd).coeff d=(p.coeff d).snd := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    simp only [eval₂_C]
    change (C a.snd).coeff d=((C a).coeff d).snd
    rw [coeff_C,coeff_C]
    split <;> simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    simp only [eval₂_mul,eval₂_X,TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl,smul_zero,zero_add,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
    rw [coeff_mul_X',coeff_mul_X']
    split <;> simp [hp]

end Dual


section Chart
open TrivSqZeroExt

/-- First-order matrix substitution, with the base coefficients
embedded in the dual-number ring. -/
def dualCubicMatrix (M : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (TrivSqZeroExt R R) :=
  1+(TrivSqZeroExt.inr (1:R) : TrivSqZeroExt R R) • M.map (TrivSqZeroExt.inlHom R R)

theorem dualCubicMatrix_components (M : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (dualCubicMatrix M i j).fst=(1 : Matrix (Fin 3) (Fin 3) R) i j ∧
      (dualCubicMatrix M i j).snd=M i j := by
  simp [dualCubicMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    TrivSqZeroExt.inlHom,MulOpposite.smul_eq_mul_unop]
  split <;> simp

theorem cubicWeierstrassTangent_dual (A B : R) (M : Matrix (Fin 3) (Fin 3) R) (i : Fin 10) :
    ((bind₁ (fun j : Fin 3=>∑ l : Fin 3,C (dualCubicMatrix M j l)*X l)
      (ternaryCubicOfCoeffs (fun j=>TrivSqZeroExt.inl (cubicWeierstrassCoordinates A B j)))).coeff
        (cubicCoefficientMonomial i)).snd=cubicWeierstrassTangent A B M i := by
  let P := MvPolynomial (Fin 3) R
  let φ : TrivSqZeroExt R R→+*TrivSqZeroExt P P := dualRingMap (C : R→+*P)
  let g (j : Fin 3) : TrivSqZeroExt P P := TrivSqZeroExt.inl (X j)
  let f (j : Fin 3) : MvPolynomial (Fin 3) (TrivSqZeroExt R R) :=
    ∑ l : Fin 3,C (dualCubicMatrix M j l)*X l
  let h (j : Fin 3) : TrivSqZeroExt P P := eval₂ φ g (f j)
  have hcomp (j : Fin 3) :
      (h j).fst=X j ∧ (h j).snd=∑ l : Fin 3,C (M j l)*X l := by
    constructor
    · change (eval₂Hom φ g (f j)).fst=_
      simp only [f,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
      change (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).fst=_
      rw [show ((∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).fst)=
        (∑ l : Fin 3,(φ (dualCubicMatrix M j l)*g l).fst) by
          change (TrivSqZeroExt.fstHom P P P) (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l)=_
          exact map_sum (TrivSqZeroExt.fstHom P P P) (fun l : Fin 3=>φ (dualCubicMatrix M j l)*g l) Finset.univ]
      simp only [TrivSqZeroExt.fst_mul,g,TrivSqZeroExt.fst_inl]
      simp only [φ,dualRingMap_fst]
      change (∑ l : Fin 3,C (dualCubicMatrix M j l).fst*X l)=X j
      simp_rw [(dualCubicMatrix_components M _ _).1]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    · change (eval₂Hom φ g (f j)).snd=_
      simp only [f,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
      change (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).snd=_
      rw [show ((∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).snd)=
        (∑ l : Fin 3,(φ (dualCubicMatrix M j l)*g l).snd) by
          change (TrivSqZeroExt.sndHom P P) (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l)=_
          exact map_sum (TrivSqZeroExt.sndHom P P) (fun l : Fin 3=>φ (dualCubicMatrix M j l)*g l) Finset.univ]
      simp only [TrivSqZeroExt.snd_mul,g,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,
        smul_zero,zero_add,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
      change (∑ l : Fin 3,C (dualCubicMatrix M j l).snd*X l)=_
      simp_rw [(dualCubicMatrix_components M _ _).2]
  have he : (eval₂ φ g (bind₁ f
    (ternaryCubicOfCoeffs (fun j=>TrivSqZeroExt.inl (cubicWeierstrassCoordinates A B j))))).snd =
      ternaryCubicOfCoeffs (cubicWeierstrassTangent A B M) := by
    change (eval₂Hom φ g (bind₁ f _)).snd=_
    rw [eval₂Hom_bind₁]
    change (eval₂Hom φ h _).snd=_
    simp [ternaryCubicOfCoeffs,cubicWeierstrassCoordinates,cubicWeierstrassTangent,
      φ,pow_succ,smul_eq_mul,MulOpposite.smul_eq_mul_unop,hcomp,Fin.sum_univ_three,
      map_ofNat]
    ring
  rw [←dualPolynomial_snd_coeff]
  change ((eval₂ φ g (bind₁ f _)).snd).coeff (cubicCoefficientMonomial i)=_
  rw [he,ternaryCubicOfCoeffs_coeff]

end Chart


theorem slChartTangent_map' {S : Type} [CommRing S] {s : ℕ} (φ : R→+*S) (i : SLChartIndex s) :
    (slChartTangent (R:=R) i).map φ=slChartTangent (R:=S) i := by
  cases i <;> simp [slChartTangent,Matrix.map_single,Matrix.map_add,Matrix.map_sub]

/-- The actual chart Jacobian column at zero is the computed
Weierstrass section tangent in the corresponding SL direction. -/
theorem cubicSLChart_weierstrass_derivative (A B : R) (i : Fin 10) (j : SLChartIndex 2) :
    eval (fun _=>0) (pderiv (cubicChartIndex j) (cubicSLChart (cubicWeierstrassCoordinates A B) i)) =
      cubicWeierstrassTangent A B (slChartTangent j) i := by
  let φ := TrivSqZeroExt.inlHom R R
  have hd := (pderiv_zero_eq_dual (cubicSLChart (cubicWeierstrassCoordinates A B) i) (cubicChartIndex j)).2
  rw [←hd,←eval_map,cubicSLChart_map]
  simp only [Equiv.apply_eq_iff_eq]
  rw [slChart_at_vector (Finset.univ (α:=SLChartIndex 2)).toList
    (Finset.nodup_toList _) j (Finset.mem_toList.mpr (Finset.mem_univ _)),←slChartTangent_map' φ]
  change ((bind₁ (fun row : Fin 3=>∑ l : Fin 3,C (dualCubicMatrix (slChartTangent j) row l)*X l)
      (ternaryCubicOfCoeffs (fun j=>TrivSqZeroExt.inl (cubicWeierstrassCoordinates A B j)))).coeff
        (cubicCoefficientMonomial i)).snd=cubicWeierstrassTangent A B (slChartTangent j) i
  exact cubicWeierstrassTangent_dual A B (slChartTangent j) i


def cubicWeierstrassTangentLinear (A B : R) :
    Matrix (Fin 3) (Fin 3) R→ₗ[R] (Fin 10→R) where
  toFun := cubicWeierstrassTangent A B
  map_add' M N := by
    funext i
    fin_cases i <;> simp [cubicWeierstrassTangent,Matrix.add_apply] <;> ring
  map_smul' r M := by
    funext i
    fin_cases i <;> simp [cubicWeierstrassTangent,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- All eight columns of the actual chart Jacobian at zero are
linearly independent at every Weierstrass section point, in
characteristics other than two and three. -/
theorem cubicSLChart_weierstrass_rank {k : Type} [Field k] (h₂ : (2:k)≠0) (h₃ : (3:k)≠0)
    (A B : k) :
    LinearIndependent k (fun j : SLChartIndex 2=>fun i : Fin 10=>
      eval (fun _=>0) (pderiv (cubicChartIndex j) (cubicSLChart (cubicWeierstrassCoordinates A B) i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let M := ∑ j,c j • slChartTangent (R:=k) j
  have htr : M.trace=0 := by
    simp [M,Matrix.trace_sum,Matrix.trace_smul,slChartTangent_trace_zero]
  have hcol (j : SLChartIndex 2) :
      (fun i : Fin 10=>eval (fun _=>0) (pderiv (cubicChartIndex j)
        (cubicSLChart (cubicWeierstrassCoordinates A B) i))) =
        cubicWeierstrassTangentLinear A B (slChartTangent j) :=
    funext fun i=>cubicSLChart_weierstrass_derivative A B i j
  simp_rw [hcol,←map_smul,←map_sum] at hc
  have hzero : M=0 := cubicWeierstrassTangent_injective h₂ h₃ A B htr hc
  exact Fintype.linearIndependent_iff.mp slChartTangent_independent c hzero j


set_option maxHeartbeats 6000000 in
/-- The eight displayed output coordinates give an invertible
actual square chart Jacobian throughout the Weierstrass section. -/
theorem cubicSLChart_weierstrass_minor {k : Type} [Field k] (h₂ : (2:k)≠0) (h₃ : (3:k)≠0)
    (A B : k) :
    (Matrix.of fun i j : Fin 8=>eval (fun _=>0)
      (pderiv j (cubicSLChart (cubicWeierstrassCoordinates A B) (cubicWeierstrassProjection i)))).det≠0 := by
  intro hdet
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c := fun j : SLChartIndex 2=>v (cubicChartIndex j)
  let M := ∑ j,c j • slChartTangent (R:=k) j
  have htr : M.trace=0 := by simp [M,Matrix.trace_sum,Matrix.trace_smul,slChartTangent_trace_zero]
  have hz (i : Fin 8) : cubicWeierstrassTangent A B M (cubicWeierstrassProjection i)=0 := by
    have hi : ∑ j : Fin 8,eval (fun _=>0)
        (pderiv j (cubicSLChart (cubicWeierstrassCoordinates A B) (cubicWeierstrassProjection i)))*v j=0 :=
      congrFun he i
    rw [←Equiv.sum_comp cubicChartIndex] at hi
    simp_rw [cubicSLChart_weierstrass_derivative] at hi
    have hlin : cubicWeierstrassTangentLinear A B M =
        ∑ j,c j • cubicWeierstrassTangentLinear A B (slChartTangent j) := by
      simp [M,map_sum,map_smul]
    change cubicWeierstrassTangentLinear A B M (cubicWeierstrassProjection i)=0
    rw [hlin]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change ∑ j,cubicWeierstrassTangent A B (slChartTangent j) (cubicWeierstrassProjection i)*c j=0 at hi
    change (∑ j,c j*cubicWeierstrassTangent A B (slChartTangent j) (cubicWeierstrassProjection i))=0
    calc
      _ = ∑ j,cubicWeierstrassTangent A B (slChartTangent j) (cubicWeierstrassProjection i)*c j :=
        Finset.sum_congr rfl fun j _=>mul_comm _ _
      _ = 0 := hi
  have hM := cubicWeierstrassTangent_projection_injective h₂ h₃ A B htr hz
  have hc := Fintype.linearIndependent_iff.mp slChartTangent_independent c hM
  apply hv
  funext j
  have h := hc (cubicChartIndex.symm j)
  simpa [c] using h


/-- Ring specialization of the actual cubic action chart as a
polynomial system, so the degree constants are chosen before
specializing the two Weierstrass parameters. -/
theorem cubicSLChart_coeff_map {S : Type} [CommRing S] (φ : R→+*S) (a : Fin 10→R) (i : Fin 10) :
    map φ (cubicSLChart a i)=cubicSLChart (fun j=>φ (a j)) i := by
  have h := cubicSLChart_map (S:=MvPolynomial (Fin 8) S)
    ((MvPolynomial.C : S→+*MvPolynomial (Fin 8) S).comp φ) a X i
  rw [←MvPolynomial.map_map,eval_map,eval₂_eta] at h
  exact h

/-- Actual section chart image lower bound with constants independent
of the residue field and of A,B. The eight coordinates from the
verified minor already distinguish this many residue points. -/
theorem cubicSLChart_weierstrass_image_bound :
    ∃ M D : ℕ, ∀ {k : Type} [Field k] [Fintype k] (A B : k)
      (_h₂ : (2:k)≠0) (_h₃ : (3:k)≠0),2*D<Fintype.card k →
      (Fintype.card k)^8≤2*M*(Finset.univ.image
        (fun t : Fin 8→k=>fun i : Fin 10=>eval t
          (cubicSLChart (cubicWeierstrassCoordinates A B) i))).card := by
  let R₀ := MvPolynomial (Fin 2) ℤ
  let p (i : Fin 8) : MvPolynomial (Fin 8) R₀ :=
    cubicSLChart (cubicWeierstrassCoordinates (X 0) (X 1)) (cubicWeierstrassProjection i)
  obtain ⟨M,D,hMD⟩ := regularPolynomialImage_bound p
  refine ⟨M,D,?_⟩
  intro k _ _ A B h₂ h₃ hq
  let φ : R₀→+*k := eval₂Hom (Int.castRingHom k) ![A,B]
  have hφA : φ (MvPolynomial.X 0)=A := by
    change (MvPolynomial.eval₂ (Int.castRingHom k) (![A,B] : Fin 2→k) (X 0))=A
    rw [MvPolynomial.eval₂_X]
    rfl
  have hφB : φ (MvPolynomial.X 1)=B := by
    change (MvPolynomial.eval₂ (Int.castRingHom k) (![A,B] : Fin 2→k) (X 1))=B
    rw [MvPolynomial.eval₂_X]
    rfl
  have hmap (i : Fin 8) : map φ (p i)=
      cubicSLChart (cubicWeierstrassCoordinates A B) (cubicWeierstrassProjection i) := by
    dsimp [p]
    rw [cubicSLChart_coeff_map]
    congr 1
    funext j
    fin_cases j <;> simp [cubicWeierstrassCoordinates, hφA,hφB]
  have hJac : (Matrix.of fun i j=>eval (fun _=>0) (pderiv j (map φ (p i)))).det≠0 := by
    simp_rw [hmap]
    exact cubicSLChart_weierstrass_minor h₂ h₃ A B
  have h := hMD φ 0 hq hJac
  simp_rw [hmap] at h
  let U := Finset.univ.image (fun t : Fin 8→k=>fun i : Fin 10=>
    eval t (cubicSLChart (cubicWeierstrassCoordinates A B) i))
  have he : (Finset.univ.image (fun t : Fin 8→k=>fun i : Fin 8=>
      eval t (cubicSLChart (cubicWeierstrassCoordinates A B) (cubicWeierstrassProjection i)))) =
      U.image (fun x i=>x (cubicWeierstrassProjection i)) := by
    simp [U,Finset.image_image,Function.comp_def]
  rw [he] at h
  exact h.trans (Nat.mul_le_mul_left (2*M) Finset.card_image_le)

end SelmerRank
