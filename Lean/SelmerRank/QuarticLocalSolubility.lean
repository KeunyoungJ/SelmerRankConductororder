import SelmerRank.QuarticLocalComparison

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite NumberField
open SelmerRank.QuarticDescent SelmerRank.QuarticPoint
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.QuarticComparison
variable {K : Type} [Field K] [NumberField K]

def HasModel {M : Type} [Field M] (φ : K →+* M) (p : Pair K) (f : Fiber p) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) M, g.det ≠ 0 ∧
    ((f.val.map φ).transform g = trivialQuartic (φ p.val.1) (φ p.val.2) ∨
     ∃ a b : M, b^2 = a^3+φ p.val.1*a+φ p.val.2 ∧
       (f.val.map φ).transform g = pointQuartic (φ p.val.1) a b)

theorem soluble_iff {M : Type} [Field M] (φ : K →+* M) (p : Pair K) (f : Fiber p) :
    SolubleAt φ f.val ↔ HasModel φ p f := by
  let : CharZero M := charZero_of_injective_ringHom φ.injective
  let t := f.val.map φ
  have hA : t.normalizedA = φ p.val.1 := by
    rw [←f.property.1]
    simp [t,BinaryQuartic.normalizedA,f.val.map_I,map_div₀,map_neg,map_ofNat]
  have hB : t.normalizedB = φ p.val.2 := by
    rw [←f.property.2.1]
    simp [t,BinaryQuartic.normalizedB,f.val.map_J,map_div₀,map_neg,map_ofNat]
  constructor
  · rintro ⟨x,y,w,hxy,he⟩
    by_cases hw : w = 0
    · have hz : t.eval x y = 0 := by rw [← show w^2 = t.eval x y from he,hw]; norm_num
      obtain ⟨g,hg,ht⟩ := t.rational_root_trivial ((f.val.map_nonsingular φ).mpr f.property.2.2)
        x y hxy hz
      rw [hA,hB] at ht
      exact ⟨g,hg,.inl ht⟩
    · obtain ⟨g,a,b,hg,hp,ht⟩ := QuarticHalf.normalForm t x y w hxy hw he
      rw [hA,hB] at hp
      rw [hA] at ht
      exact ⟨g,hg.trans_ne hw,.inr ⟨a,b,hp,ht⟩⟩
  · rintro ⟨g,hg,hm⟩
    have hn : g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
      by_contra! hh
      exact hg (by simp [Matrix.det_fin_two,hh.1,hh.2])
    have hv := (f.val.map φ).transform_eval g 1 0
    simp only [mul_one,mul_zero,add_zero] at hv
    have h : g.det^2 * ((f.val.map φ).transform g).eval 1 0 =
        (f.val.map φ).eval (g 0 0) (g 1 0) := by
      rw [hv,←mul_assoc,←mul_pow,mul_inv_cancel₀ hg,one_pow,one_mul]
    rcases hm with h₀ | ⟨a,b,_,h₁⟩
    · exact ⟨_,_,0,hn,by rw [←h,h₀]; simp [trivialQuartic,BinaryQuartic.eval]⟩
    · exact ⟨_,_,g.det,hn,by rw [←h,h₁]; simp [pointQuartic,BinaryQuartic.eval]⟩


variable (p : Pair K)
local notation "W" => shortCurve p

theorem hasModel_iff_localModel {M : Type} [Field M] [Algebra K M] [CharZero M] (f : Fiber p) :
    HasModel (algebraMap K M) p f ↔ LocalModel (M:=M) p f := by
  constructor
  · rintro ⟨g,hg,hm⟩
    let g' := GeneralLinearGroup.mkOfDetNeZero g hg
    rcases hm with h|⟨a,b,he,h⟩
    · refine ⟨0,ProjGenLinGroup.mk g',?_⟩
      rw [quarticProjective_smul_mk]
      exact h
    · have hE : (W⁄M).toAffine.Equation a b := by
        apply (Affine.equation_iff _ _).mpr
        simpa [shortCurve] using he
      let hn := Affine.equation_iff_nonsingular.mp hE
      refine ⟨Affine.Point.some a b hn,ProjGenLinGroup.mk g',?_⟩
      rw [quarticProjective_smul_mk]
      exact h
  · rintro ⟨P,g,h⟩
    obtain ⟨g',rfl⟩ := ProjGenLinGroup.mk_surjective g
    rw [quarticProjective_smul_mk] at h
    refine ⟨g'.val,g'.det_ne_zero,?_⟩
    cases P with
    | zero => exact .inl h
    | some a b hn =>
      exact .inr ⟨a,b,shortPoint_equation (W⁄M) a b hn,h⟩

theorem local_soluble_iff {M : Type} [Field M] [Algebra K M] [CharZero M]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) (f : Fiber p) :
    SolubleAt (algebraMap K M) f.val ↔ localKummerImage (L:=M) W i (orbitClass p f) :=
  (soluble_iff _ p f).trans ((hasModel_iff_localModel p f).trans (local_model_iff p i f))

theorem localComparison : LocalComparison p := by
  intro f
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun v => ?_)
  · let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact local_soluble_iff p (finitePlaceEmbedding v) f
  · let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact local_soluble_iff p (infinitePlaceEmbedding v) f

end SelmerRank.QuarticComparison
