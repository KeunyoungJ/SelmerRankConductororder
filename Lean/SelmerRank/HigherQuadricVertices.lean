import SelmerRank.HigherQuadricKernel

/-! A vertex of a singular member lying on both quadrics gives a
double root of the binary quartic. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix Module
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k]

theorem vertex_basis (x : Fin 4 → k) (hx : x ≠ 0) :
    ∃ H : Matrix (Fin 4) (Fin 4) k, H.det ≠ 0 ∧ H *ᵥ Pi.single 0 1 = x := by
  have ha : LinearIndependent k ![x] := (linearIndependent_subsingleton_index_iff _).mpr (by
    intro i
    fin_cases i
    exact hx)
  obtain ⟨b,hb⟩ := exists_linearIndependent_snoc_of_lt_finrank ha (show 1 < finrank k (Fin 4 → k) by simp)
  obtain ⟨c,hc⟩ := exists_linearIndependent_snoc_of_lt_finrank hb (show 2 < finrank k (Fin 4 → k) by simp)
  obtain ⟨d,hd⟩ := exists_linearIndependent_snoc_of_lt_finrank hc (show 3 < finrank k (Fin 4 → k) by simp)
  let H : Matrix (Fin 4) (Fin 4) k := Matrix.of fun i j => (Fin.snoc (α:=fun _ => Fin 4 → k) (Fin.snoc (Fin.snoc ![x] b) c) d j) i
  refine ⟨H,?_,?_⟩
  · rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.linearIndependent_col_iff_isUnit]
    exact hd
  · rw [mulVec_single_one]
    ext i
    simp [H,Matrix.col_apply]

theorem vertex_double (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k))
    (M N : Matrix (Fin 4) (Fin 4) k) (hM : M.transpose = M)
    (x : Fin 4 → k) (hx : x ≠ 0) (h : M *ᵥ x = 0) (hn : x ⬝ᵥ (N *ᵥ x) = 0) :
    (quadricResolventQuartic M N).a₀ = 0 ∧ (quadricResolventQuartic M N).a₁ = 0 := by
  obtain ⟨H,hH,he⟩ := vertex_basis x hx
  let Q := H.transpose * M * H
  let P := H.transpose * N * H
  have hQ : Q.transpose = Q := by rw [show Q = _ from rfl,transpose_mul,transpose_mul,transpose_transpose,hM,←mul_assoc]
  have hc (j : Fin 4) : Q j 0 = 0 := by
    have hm : Q *ᵥ Pi.single 0 1 = 0 := by
      rw [show Q = _ from rfl,←mulVec_mulVec,←mulVec_mulVec,he,h,mulVec_zero]
    simpa only [mulVec_single_one,Matrix.col_apply,Pi.zero_apply] using congrFun hm j
  have hp : P 0 0 = 0 := by
    rw [←he,show ∀ v : Fin 4 → k, (H *ᵥ Pi.single 0 1) ⬝ᵥ v = Pi.single 0 1 ⬝ᵥ (H.transpose *ᵥ v) by
      intro v; rw [dotProduct_mulVec,vecMul_transpose],mulVec_mulVec,
      mulVec_mulVec,mulVec_single_one,single_dotProduct,one_mul] at hn
    exact hn
  obtain ⟨h₀,h₁⟩ := resolvent_double_root Q P
    (fun j => (congrArg (fun M => M j 0) hQ).trans (hc j)) hc hp
  have hf : quadricResolventQuartic Q P =
      (quadricResolventQuartic M N).scaleCoeffs (H.det^2) := by
    apply binaryQuartic_eq_of_eval_eq_domain h₂ h₃
    intro a b
    rw [BinaryQuartic.scaleCoeffs_eval,quadricResolventQuartic_eval,quadricResolventQuartic_eval,
      quadricResolvent,quadricResolvent]
    unfold Q P
    rw [show a • (H.transpose * M * H) + b • (H.transpose * N * H) =
      H.transpose * (a • M + b • N) * H by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc],
      det_mul,det_mul,det_transpose]
    ring
  rw [hf] at h₀ h₁
  exact ⟨(mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ hH),
    (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hH)⟩


variable [Fintype k]

theorem vertex_affine (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k))
    (Q P : Matrix (Fin 4) (Fin 4) k) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (t : k) (h : pencilVertices Q P (some t) ⊆ commonZeros Q P)
    (hz : (quadricResolventQuartic Q P).affinePolynomial.eval t = 0) :
    (quadricResolventQuartic Q P).affinePolynomial.derivative.eval t = 0 := by
  let f := quadricResolventQuartic Q P
  let M := t • Q + P
  have he : quadricResolventQuartic M Q = (f.translate t).reverse := by
    apply binaryQuartic_eq_of_eval_eq_domain h₂ h₃
    intro x y
    rw [BinaryQuartic.reverse_eval,BinaryQuartic.translate,BinaryQuartic.substitute_eval,
      show f = _ from rfl,quadricResolventQuartic_eval,quadricResolventQuartic_eval]
    unfold quadricResolvent M
    congr 2
    ext i j
    simp [smul_eq_mul]
    ring
  have hd : M.det = 0 := by
    rw [←f.translate_a4 t,←show (quadricResolventQuartic M Q).a₀ = (f.translate t).a₄ from
      congrArg BinaryQuartic.a₀ he,resolvent_a0] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by simpa [show (16:k) = 2^4 by ring] using pow_ne_zero 4 h₂)
  have hm : ¬Function.Injective M.mulVec :=
    fun h => ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h)).ne_zero hd
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hm
  have hx : x-y ≠ 0 := sub_ne_zero.mpr hne
  have hu : M *ᵥ (x-y) = 0 := by rw [mulVec_sub,hxy,sub_self]
  have hn := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hu⟩))).2.1
  have hM : M.transpose = M := by rw [show M = _ from rfl,transpose_add,transpose_smul,hQ,hP]
  have hr := (vertex_double h₂ h₃ M Q hM _ hx hu hn).2
  rw [he] at hr
  exact (f.translate_a3 t).symm.trans hr


theorem vertex_nonsquare (h₂ : 2 ≠ (0:k)) (h₃ : 3 ≠ (0:k)) (hc : ringChar k ≠ 2)
    (Q P : Matrix (Fin 4) (Fin 4) k) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hr : ∀ u, 3 ≤ (pencilMember Q P u).rank)
    (hs : ∀ x ∈ commonZeros Q P, x ≠ 0 →
      ∀ i j, (Q *ᵥ x) i * (P *ᵥ x) j - (Q *ᵥ x) j * (P *ᵥ x) i = 0) :
    let f := quadricResolventQuartic Q P
    (f.a₀ ≠ 0 → ¬IsSquare f.a₀) ∧
      (∀ t : k, f.affinePolynomial.eval t ≠ 0 → ¬IsSquare (f.affinePolynomial.eval t)) ∧
      ∀ t : k, f.affinePolynomial.eval t = 0 → f.affinePolynomial.derivative.eval t = 0 := by
  intro f
  have h := pencil_character h₂ hc Q P hQ hP hr hs
  have hn (u : Option k) (hz : 16 * (pencilMember Q P u).det ≠ 0) :
      ¬IsSquare (16 * (pencilMember Q P u).det) := by
    have ha := (h u).1
    have hd := right_ne_zero_of_mul hz
    have hb : ¬IsSquare (pencilMember Q P u).det :=
      fun he => ha ((quadraticChar_one_iff_isSquare hd).mpr he)
    rw [show (16:k) = 4^2 by ring]
    intro he
    apply hb
    have e := he.div (show IsSquare ((4:k)^2) from ⟨4,pow_two _⟩)
    have h₄ : (4:k) ≠ 0 := by rw [show (4:k)=2^2 by ring]; exact pow_ne_zero _ h₂
    rwa [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ h₄)] at e
  refine ⟨?_,?_,fun t => vertex_affine h₂ h₃ Q P hQ hP t (h (some t)).2⟩
  · rw [show f = _ from rfl,resolvent_a0]
    exact hn none
  · intro t
    rw [show f = _ from rfl,BinaryQuartic.affinePolynomial_eval,quadricResolventQuartic_eval,
      quadricResolvent,one_smul]
    exact hn (some t)

end SelmerRank.HigherRecord

