import SelmerRank.HigherOrrSL
import SelmerRank.IntegralBoxPacking
import SelmerRank.HigherArchWindow

/-! Finitely many right cosets suffice for the inverse of an integral
row matrix after correcting its determinant. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) (𝓞 K)
local notation "G" => GL (Fin (n+1)) K
local notation "ι" => algebraMap (𝓞 K) K

omit [NumberField K] in
theorem orr_integral_comparison (B C : M) (hB : B.det ≠ 0)
    (he : B.det = C.det) (h : ∀ i j, B.det ∣ C i j - B i j) :
    ∃ γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K), B * γ.val = C := by
  choose a ha using h
  let A : M := Matrix.of a
  have hA : C = B + B.det • A := by
    apply Matrix.ext
    intro i j
    change C i j = B i j + B.det * a i j
    exact sub_eq_iff_eq_add'.mp (ha i j)
  let X := 1 + B.adjugate * A
  have hX : B * X = C := by
    rw [hA,show X = _ from rfl,mul_add,mul_one,←mul_assoc,mul_adjugate,smul_mul,one_mul]
  have hx : X.det = 1 := by
    apply mul_left_cancel₀ hB
    rw [←det_mul,hX,he,mul_one]
  exact ⟨⟨X,hx⟩,hX⟩

def orrRowMatrix (B : M) (hB : B.det ≠ 0) : G :=
  GeneralLinearGroup.mkOfDetNeZero (B.map ι) (by
    rw [←show ι B.det = (B.map ι).det from RingHom.map_det _ B]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hB)

def orrLastScale (n : ℕ) (t : Kˣ) : GL (Fin (n+1)) K :=
  HigherUnipotent.diagonalGL (fun i => if i = Fin.last n then t.val else 1) (fun i => by split <;> simp)

theorem orr_last_det (t : Kˣ) : GeneralLinearGroup.det (orrLastScale n t) = t := by
  apply Units.ext
  change (Matrix.diagonal (fun i : Fin (n+1) => if i = Fin.last n then t.val else 1)).det = _
  rw [det_diagonal]
  simp

def orrRowDet (B : M) (hB : B.det ≠ 0) : Kˣ :=
  Units.mk0 (ι B.det) ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hB)

def orrNormalizedRows (B : M) (hB : B.det ≠ 0) : G :=
  orrLastScale n (orrRowDet B hB)⁻¹ * orrRowMatrix B hB

theorem orr_normalized_det (B : M) (hB : B.det ≠ 0) :
    GeneralLinearGroup.det (orrNormalizedRows B hB) = 1 := by
  rw [orrNormalizedRows,map_mul,orr_last_det,inv_mul_eq_one]
  apply Units.ext
  exact RingHom.map_det _ B


theorem orr_normalized_comparison (B C : M) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (he : B.det = C.det) (h : ∀ i j, B.det ∣ C i j - B i j) :
    ∃ γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K),
      (orrNormalizedRows B hB)⁻¹ =
        SpecialLinearGroup.mapGL K γ * (orrNormalizedRows C hC)⁻¹ := by
  obtain ⟨γ,hγ⟩ := orr_integral_comparison B C hB he h
  have hrow : orrRowMatrix B hB * SpecialLinearGroup.mapGL K γ = orrRowMatrix C hC := by
    apply Units.ext
    change B.map ι * γ.val.map ι = C.map ι
    rw [←RingHom.mapMatrix_apply,←RingHom.mapMatrix_apply,←RingHom.mapMatrix_apply,
      ←map_mul,hγ]
  have hd : orrRowDet B hB = orrRowDet C hC := Units.ext (congrArg ι he)
  refine ⟨γ,?_⟩
  have hu : orrNormalizedRows B hB * SpecialLinearGroup.mapGL K γ = orrNormalizedRows C hC := by
    rw [orrNormalizedRows,orrNormalizedRows,hd,mul_assoc,hrow]
  rw [←hu,_root_.mul_inv_rev,mul_inv_cancel_left]

theorem orr_residue_representatives (a : 𝓞 K) (ha : a ≠ 0) :
    ∃ D : Finset G, (∀ d ∈ D, GeneralLinearGroup.det d = 1) ∧
      ∀ (B : M) (hB : B.det ≠ 0), B.det = a →
        ∃ γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K), ∃ d ∈ D,
          (orrNormalizedRows B hB)⁻¹ = SpecialLinearGroup.mapGL K γ * d := by
  let I := Ideal.span {a}
  let : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ (Ideal.span_singleton_eq_bot.not.mpr ha)
  let X := {B : M // B.det = a}
  let f : X → Matrix (Fin (n+1)) (Fin (n+1)) (𝓞 K ⧸ I) := fun B => B.val.map (Ideal.Quotient.mk _)
  let T := Set.range f
  let : Fintype T := Fintype.ofFinite _
  let v (x : T) := x.property.choose
  let d (x : T) := (orrNormalizedRows (v x).val ((v x).property.trans_ne ha))⁻¹
  refine ⟨Finset.univ.image d,?_,fun B hB h => ?_⟩
  · intro g hg
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg
    rw [show d x = _ from rfl,map_inv,orr_normalized_det,inv_one]
  · let x : T := ⟨f ⟨B,h⟩,⟨_,rfl⟩⟩
    have he : f (v x) = f ⟨B,h⟩ := x.property.choose_spec
    have hm (i j : Fin (n+1)) : B.det ∣ (v x).val i j - B i j := by
      rw [h,←Ideal.mem_span_singleton]
      exact Ideal.Quotient.eq.mp (congrFun (congrFun he i) j)
    obtain ⟨γ,hγ⟩ := orr_normalized_comparison B (v x).val hB
      ((v x).property.trans_ne ha) (h.trans (v x).property.symm) hm
    exact ⟨γ,d x,Finset.mem_image_of_mem _ (Finset.mem_univ x),hγ⟩


theorem orr_finite_representatives (T : Finset (𝓞 K)) :
    ∃ D : Finset G, (∀ d ∈ D, GeneralLinearGroup.det d = 1) ∧
      ∀ (B : M) (hB : B.det ≠ 0), B.det ∈ T →
        ∃ γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K), ∃ d ∈ D,
          (orrNormalizedRows B hB)⁻¹ = SpecialLinearGroup.mapGL K γ * d := by
  let U := T.filter (· ≠ 0)
  have h (a : U) := orr_residue_representatives (n:=n) a.val (Finset.mem_filter.mp a.property).2
  choose F hF hR using h
  refine ⟨Finset.univ.biUnion F,?_,fun B hB hb => ?_⟩
  · intro d hd
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hd
    exact hF a d ha
  · let a : U := ⟨B.det,Finset.mem_filter.mpr ⟨hb,hB⟩⟩
    obtain ⟨γ,d,hd,he⟩ := hR a B hB rfl
    exact ⟨γ,d,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hd⟩,he⟩


theorem orr_bounded_representatives (A : ℝ) (hA : 0 ≤ A) :
    ∃ D : Finset G, (∀ d ∈ D, GeneralLinearGroup.det d = 1) ∧
      ∀ (B : M) (hB : B.det ≠ 0), (∀ v : InfinitePlace K, ‖algebraMap K v.Completion (ι B.det)‖ ≤ A) →
        ∃ γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K), ∃ d ∈ D,
          (orrNormalizedRows B hB)⁻¹ = SpecialLinearGroup.mapGL K γ * d := by
  obtain ⟨D,hD,h⟩ := orr_finite_representatives (n:=n) (integralArchBox_finite (K:=K) A hA).toFinset
  refine ⟨D,hD,fun B hB hb => h B hB ((integralArchBox_finite A hA).mem_toFinset.mpr ?_)⟩
  exact norm_mixed (ι B.det) A hb

end SelmerRank.HigherRecord
