import SelmerRankManuscript.SAVWeierstrass
import SelmerRank.AbsoluteRankParity

/-! The Sha finiteness input from the standard group variety of a nonsingular
Weierstrass cubic and the finiteness theorem for SAV's localization kernel. -/
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

/-- Silverman, The Arithmetic of Elliptic Curves, second edition,
III.3.1(c), III.2.3 and III.3.6. Use the smooth plane cubic with origin
[0:1:0]. Its addition and inverse are morphisms over the base field.
The homogeneous coordinates of its geometric points are natural in the
field, and affine addition is the secant or tangent formula. -/
def SilvermanWeierstrassModel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K), W.IsElliptic →
    ∃ (A : SAV.AbVar K)
      (c : ∀ (F : Type) [Field F] [Algebra K F] [IsAlgClosed F],
        A.Point F → Projective.PointClass F),
      (∀ (F : Type) [Field F] [Algebra K F] [IsAlgClosed F],
        Function.Injective (c F) ∧
        (∀ z, (∃ P, c F P = z) ↔
          ∃ p : Fin 3 → F, p ≠ 0 ∧ (W⁄F).toProjective.Equation p ∧ ⟦p⟧ = z) ∧
        c F 0 = ⟦![0,1,0]⟧ ∧
        ∀ (P Q : A.Point F) (x₁ x₂ y₁ y₂ : F),
          c F P = ⟦![x₁,y₁,1]⟧ → c F Q = ⟦![x₂,y₂,1]⟧ →
          if x₁ = x₂ ∧ y₁ + y₂ + (W⁄F).a₁*x₂ + (W⁄F).a₃ = 0 then
            c F (P+Q) = ⟦![0,1,0]⟧
          else
            let l := if x₁ = x₂ then
              (3*x₁^2 + 2*(W⁄F).a₂*x₁ + (W⁄F).a₄ - (W⁄F).a₁*y₁) /
                (2*y₁ + (W⁄F).a₁*x₁ + (W⁄F).a₃)
              else (y₂-y₁)/(x₂-x₁)
            let x₃ := l^2 + (W⁄F).a₁*l - (W⁄F).a₂ - x₁ - x₂
            let y₃ := -(l+(W⁄F).a₁)*x₃ - (y₁-l*x₁) - (W⁄F).a₃
            c F (P+Q) = ⟦![x₃,y₃,1]⟧) ∧
      ∀ (F G : Type) [Field F] [Field G] [Algebra K F] [Algebra K G]
        [IsAlgClosed F] [IsAlgClosed G] (f : F →ₐ[K] G) (P : A.Point F),
          c G (A.map f P) = projectiveClassMap f.toRingHom (c F P)

/-- Use the coordinate formula to obtain the natural point equivalences
needed for the injection into the localization kernel of `SAV.main`. -/
theorem point_sha_finiteness_of_sav (hgeom : SilvermanWeierstrassModel)
    (hfin : SAV.Theorem1_2) : PointShaFinitenessInput := by
  intro K _ _ W hW
  let : W.IsElliptic := hW
  obtain ⟨A,c,hc,hn⟩ := hgeom K W hW
  have hE (F : Type) [Field F] [Algebra K F] [IsAlgClosed F] :
      ∃ e : A.Point F ≃+ (W⁄F).toProjective.Point, ∀ P, (e P).point = c F P := by
    let : (W⁄F).IsElliptic := by
      change (W.map (algebraMap K F)).IsElliptic
      infer_instance
    obtain ⟨hi,hr,hzero,hsum⟩ := hc F
    apply projective_add_equiv_from_coordinates (W⁄F) (c F) hi hr hzero
    intro P Q x₁ x₂ y₁ y₂ hp hq
    specialize hsum P Q x₁ x₂ y₁ y₂ hp hq
    split at hsum
    · rename_i hv
      rw [ite_eq_left hv]
      exact hsum
    · rename_i hv
      rw [ite_eq_right hv]
      have hs : (W⁄F).toAffine.slope x₁ x₂ y₁ y₂ =
          if x₁ = x₂ then
            (3*x₁^2 + 2*(W⁄F).a₂*x₁ + (W⁄F).a₄ - (W⁄F).a₁*y₁) /
              (2*y₁ + (W⁄F).a₁*x₁ + (W⁄F).a₃)
          else (y₂-y₁)/(x₂-x₁) := by
        split
        · rename_i hx
          subst x₂
          have hy : y₁ = y₂ := by
            have h₁ := (projective_equation_class (W⁄F) _).mpr ((hr _).mp ⟨P,hp⟩)
            have h₂ := (projective_equation_class (W⁄F) _).mpr ((hr _).mp ⟨Q,hq⟩)
            obtain ⟨R,hR⟩ := h₁
            obtain ⟨S,hS⟩ := h₂
            have hR' : (W⁄F).toAffine.Equation x₁ y₁ :=
              (Projective.equation_some ..).mp ((Projective.nonsingularLift_iff _).mp
                (hR ▸ R.nonsingular)).1
            have hS' : (W⁄F).toAffine.Equation x₁ y₂ :=
              (Projective.equation_some ..).mp ((Projective.nonsingularLift_iff _).mp
                (hS ▸ S.nonsingular)).1
            rcases Affine.Y_eq_of_X_eq hR' hS' rfl with eq|eq
            · exact eq
            · exact (hv ⟨rfl,by rw [eq,Affine.negY]; ring⟩).elim
          subst y₂
          exact projective_tangent_slope _ _ _ (fun he => hv ⟨rfl,by linear_combination he⟩)
        · rename_i hx
          rw [Affine.slope_of_X_ne hx, ← neg_sub y₂ y₁, ← neg_sub x₂ x₁, neg_div_neg_eq]
      rw [hs]
      exact hsum
  choose E hcoord using hE
  apply sav_sha_finite_of_projective_points W A E _ hfin
  intro F G _ _ _ _ _ _ f P
  rw [hcoord,hcoord]
  exact hn F G f P

end SelmerRank.HigherRecord
