import SelmerRank.HigherPfaffianPoints
import SelmerRank.HigherReductionIntegral
import SelmerRank.HigherReductionPole
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Surjective reduction over an algebraically closed fraction field
and integral homogeneous coordinates compatible with the point map. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open WeierstrassCurve IsLocalRing Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F] (A : ValuationSubring F) (W : WeierstrassCurve A) [W.IsElliptic]
local notation "φ" => IsLocalRing.residue A
local notation "E" => W.map A.subtype
local notation "V" => W.map (IsLocalRing.residue A)

omit [W.IsElliptic] in
theorem unit_affine_lift [IsAlgClosed F] [W.IsShortNF] (x y : ResidueField A)
    (h : (V).toAffine.Equation x y) :
    ∃ u z : A, φ u = x ∧ φ z = y ∧ W.toAffine.Equation u z := by
  obtain ⟨u,hu⟩ := residue_surjective x
  let b := u^3 + W.a₄*u + W.a₆
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A F b) zero_lt_two
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R:=A) (x:=q) zero_lt_two (by rw [hq]; exact isIntegral_algebraMap)
  have he : z^2 = b := by
    apply (show Function.Injective (algebraMap A F) from fun _ _ => Subtype.ext)
    rw [map_pow,hz,hq]
  have h' : (φ z)^2 = y^2 := by
    rw [←map_pow,he]
    rw [Affine.equation_iff] at h
    simpa [WeierstrassCurve.map,W.a₁_of_isShortNF,W.a₂_of_isShortNF,
      W.a₃_of_isShortNF,b,hu] using h.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h₁|h₁
  · refine ⟨u,z,hu,h₁,?_⟩
    simpa [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,b] using he
  · refine ⟨u,-z,hu,by rw [map_neg,h₁,neg_neg],?_⟩
    simpa [Affine.equation_iff,W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,b] using he

theorem unit_reduction_onto [IsAlgClosed F] [W.IsShortNF] : Function.Surjective (pointReduction A W) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    obtain ⟨u,z,hu,hz,he⟩ := unit_affine_lift A W x y h.1
    have hn : (E).toAffine.Nonsingular (u:F) (z:F) :=
      Affine.equation_iff_nonsingular.mp (he.map A.subtype)
    obtain ⟨_,hQ⟩ := pointReduction_some_integral A W hn u.property z.property
    refine ⟨.some _ _ hn,hQ.trans ?_⟩
    exact Affine.Point.some.injEq .. |>.mpr ⟨hu,hz⟩


theorem unit_point_coordinates (P : (E).toAffine.Point) :
    ∃ u : Fin 5 → A, φ ∘ u = pfaffianPoint (V) (pointReduction A W P) ∧
      ∃ c : F, c ≠ 0 ∧ A.subtype ∘ u = c • pfaffianPoint (E) P := by
  cases P with
  | zero =>
    refine ⟨![0,0,0,0,1],?_,1,one_ne_zero,?_⟩
    · funext i; fin_cases i <;> simp [pfaffianPoint,pointReduction]
    · funext i; fin_cases i <;> simp [pfaffianPoint]
  | some x y h =>
    by_cases hi : x ∈ A ∧ y ∈ A
    · let u : A := ⟨x,hi.1⟩
      let v : A := ⟨y,hi.2⟩
      obtain ⟨_,he⟩ := pointReduction_some_integral A W h hi.1 hi.2
      refine ⟨![1,u,v,u^2,u*v],?_,1,one_ne_zero,?_⟩
      · rw [he]
        funext i
        fin_cases i <;> simp [pfaffianPoint,u,v]
        · exact map_pow φ u 2
        · exact map_mul φ u v
      · funext i
        fin_cases i <;> simp [pfaffianPoint,u,v]
    · obtain ⟨hx,hy,_⟩ := reduction_pole_orders A W x y h.1 hi
      have hx' : x ≠ 0 := (map_ne_zero (A.valuation)).mp (ne_of_gt (zero_lt_one.trans hx))
      have hy' : y ≠ 0 := (map_ne_zero (A.valuation)).mp (ne_of_gt (zero_lt_one.trans (hx.trans hy)))
      have ht (z : F) (hz : A.valuation z < 1) : ∃ p : A, p.val = z ∧ φ p = 0 := by
        let p : A := ⟨z,(A.valuation_le_one_iff z).mp hz.le⟩
        exact ⟨p,rfl,by rw [IsLocalRing.residue_eq_zero_iff]; exact (A.valuation_lt_one_iff p).mpr hz⟩
      obtain ⟨p,hp,hp'⟩ := ht (x*y)⁻¹ (by
        rw [map_inv₀,map_mul]
        have he := one_lt_mul_of_lt_of_le hx (hx.trans hy).le
        exact (inv_lt_one₀ (zero_lt_one.trans he)).mpr he)
      obtain ⟨q,hq,hq'⟩ := ht y⁻¹ (by rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans (hx.trans hy))).mpr (hx.trans hy))
      obtain ⟨r,hr,hr'⟩ := ht x⁻¹ (by rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans hx)).mpr hx)
      obtain ⟨s,hs,hs'⟩ := ht (x/y) (by
        rw [map_div₀]
        rw [div_eq_mul_inv,←lt_div_iff₀ (inv_pos.mpr (zero_lt_one.trans (hx.trans hy))),one_div,inv_inv]
        exact hy)
      refine ⟨![p,q,r,s,1],?_,(x*y)⁻¹,inv_ne_zero (mul_ne_zero hx' hy'),?_⟩
      · rw [pointReduction_some_nonintegral A W h hi]
        funext i
        fin_cases i <;> simp [pfaffianPoint, hp',hq',hr',hs']
      · funext i
        fin_cases i <;> simp [pfaffianPoint,hp,hq,hr,hs] <;> field_simp


theorem unit_cross_reduction (G H : Matrix (Fin 5) (Fin 5) A)
    (P Q : (E).toAffine.Point)
    (c : F)
    (he : H.map A.subtype *ᵥ pfaffianPoint (E) P = c • (G.map A.subtype *ᵥ pfaffianPoint (E) Q)) :
    let u := H.map φ *ᵥ pfaffianPoint (V) (pointReduction A W P)
    let z := G.map φ *ᵥ pfaffianPoint (V) (pointReduction A W Q)
    ∀ i j, u i * z j = u j * z i := by
  intro u z i j
  obtain ⟨p,hp,a,_,ha⟩ := unit_point_coordinates A W P
  obtain ⟨q,hq,b,_,hb⟩ := unit_point_coordinates A W Q
  have hm (D : Matrix (Fin 5) (Fin 5) A) (f : A →+* F) (r : Fin 5 → A) :
      f ∘ (D *ᵥ r) = D.map f *ᵥ (f ∘ r) := funext (f.map_mulVec D r)
  have hn : A.subtype ∘ (H *ᵥ p) = a • (c • (G.map A.subtype *ᵥ pfaffianPoint (E) Q)) := by
    rw [hm,ha,Matrix.mulVec_smul,he]
  have hw : A.subtype ∘ (G *ᵥ q) = b • (G.map A.subtype *ᵥ pfaffianPoint (E) Q) := by
    rw [hm,hb,Matrix.mulVec_smul]
  have hc' : (H *ᵥ p) i * (G *ᵥ q) j = (H *ᵥ p) j * (G *ᵥ q) i := by
    apply (show Function.Injective A.subtype from Subtype.val_injective)
    rw [map_mul,map_mul]
    change (A.subtype ∘ (H *ᵥ p)) i * (A.subtype ∘ (G *ᵥ q)) j =
      (A.subtype ∘ (H *ᵥ p)) j * (A.subtype ∘ (G *ᵥ q)) i
    rw [hn,hw]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hr (D : Matrix (Fin 5) (Fin 5) A) (r : Fin 5 → A) :
      φ ∘ (D *ᵥ r) = D.map φ *ᵥ (φ ∘ r) := funext ((φ).map_mulVec D r)
  have hup : u = φ ∘ (H *ᵥ p) := by rw [hr,hp]
  have hvq : z = φ ∘ (G *ᵥ q) := by rw [hr,hq]
  rw [hup,hvq,Function.comp_apply,Function.comp_apply,Function.comp_apply,Function.comp_apply,
    ←map_mul,←map_mul,hc']

end SelmerRank.HigherRecord
