import SelmerRank.QuarticSectionGraph
import SelmerRank.QuarticArchBoundedSection

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint

section General
variable {F M : Type} [NormedField F] [NormedField M] [CharZero F] [CharZero M]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

omit [CharZero F] in
theorem short_section_nonsingular : 4*W.a₄^3 + 27*W.a₆^2 ≠ 0 := by
  have h := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))
  rw [Δ_of_isShortNF] at h
  exact right_ne_zero_of_mul h

def sectionRepresents (T : BinaryQuartic F → Prop) (q : SolubleOrbit W) : Prop :=
  ∃ f : SolubleFiber W, Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) f = q ∧
    T f.val.val

structure IsArchSectionFamily (s : ℝ) (T : Bool → BinaryQuartic F → Prop)
    (allowed : Bool → Prop) : Prop where
  unique : ∀ q : SolubleOrbit W, ∃! b, sectionRepresents W (T b) q
  range : ∀ b, allowed b ↔ ∃ f : SolubleFiber W, T b f.val.val
  bound : ∀ (b : Bool) (f : BinaryQuartic F), T b f → ∀ C : ℝ,
    ‖W.a₄‖ ≤ C*s^2 → ‖W.a₆‖ ≤ C*s^3 → ∀ i, ‖f.coeffs i‖ ≤ s*(6*(1+2*C))

theorem sectionRepresents_map (e : F ≃+* M) (P : W.toAffine.Point)
    (T : BinaryQuartic M → Prop) :
    letI : Algebra F M := e.toRingHom.toAlgebra
    sectionRepresents W (fun f => T (f.map e.toRingHom)) (pointOrbit W P) ↔
      sectionRepresents (W⁄M) T (pointOrbit (W⁄M) (Affine.Point.baseChange (W' := W) F M P)) := by
  let : Algebra F M := e.toRingHom.toAlgebra
  let P' := Affine.Point.baseChange (W' := W) F M P
  have hp : (pointModel W P).map e.toRingHom = pointModel (W⁄M) P' :=
    pointModel_baseChange_map W P
  constructor
  · rintro ⟨f,hf,ht⟩
    obtain ⟨g,hg⟩ := Quotient.exact hf.symm
    let g' := GeneralLinearGroup.map e.toRingHom g
    refine ⟨movedPoint (W⁄M) P' g',movedPoint_orbit (W⁄M) P' g',?_⟩
    change T (f.val.val.map e.toRingHom) at ht
    change (pointModel W P).transform g.val = f.val.val at hg
    rw [←hg,BinaryQuartic.map_transform,hp] at ht
    exact ht
  · rintro ⟨f,hf,ht⟩
    obtain ⟨g,hg⟩ := Quotient.exact hf.symm
    let g₀ := GeneralLinearGroup.map e.symm.toRingHom g
    refine ⟨movedPoint W P g₀,movedPoint_orbit W P g₀,?_⟩
    change T (((pointModel W P).transform g₀.val).map e.toRingHom)
    have hm : g₀.val.map e.toRingHom = g.val := by
      ext i j
      change e (e.symm (g.val i j)) = g.val i j
      exact e.apply_symm_apply _
    change (pointModel (W⁄M) P').transform g.val = f.val.val at hg
    rw [BinaryQuartic.map_transform,hp,hm,hg]
    exact ht

theorem archSectionFamily_of_isometry (e : F ≃+* M) (he : Isometry e) (s : ℝ)
    (T : Bool → BinaryQuartic F → Prop) (T' : Bool → BinaryQuartic M → Prop)
    (allowed : Bool → Prop) (ht : ∀ b f, T b f ↔ T' b (f.map e.toRingHom))
    (h : letI : Algebra F M := e.toRingHom.toAlgebra
         IsArchSectionFamily (W⁄M) s T' allowed) : IsArchSectionFamily W s T allowed := by
  let : Algebra F M := e.toRingHom.toAlgebra
  have hq (b : Bool) (P : W.toAffine.Point) :
      sectionRepresents W (T b) (pointOrbit W P) ↔
        sectionRepresents (W⁄M) (T' b)
          (pointOrbit (W⁄M) (Affine.Point.baseChange (W' := W) F M P)) := by
    rw [←sectionRepresents_map W e P (T' b)]
    exact exists_congr fun f => and_congr_right fun _ => ht b f.val.val
  constructor
  · intro q
    obtain ⟨P,rfl⟩ := pointOrbit_surjective W q
    simp_rw [hq]
    exact h.unique _
  · intro b
    rw [h.range]
    constructor
    · rintro ⟨f,hf⟩
      obtain ⟨Q,hQ⟩ := pointOrbit_surjective (W⁄M) (Quotient.mk _ f)
      obtain ⟨P,rfl⟩ := point_baseChange_surjective W (M:=M) e.surjective Q
      obtain ⟨f₀,_,hf₀⟩ := (hq b P).mpr ⟨f,hQ.symm,hf⟩
      exact ⟨f₀,hf₀⟩
    · rintro ⟨f,hf⟩
      obtain ⟨P,hP⟩ := pointOrbit_surjective W (Quotient.mk _ f)
      obtain ⟨f',_,hf'⟩ := (hq b P).mp ⟨f,hP.symm,hf⟩
      exact ⟨f',hf'⟩
  · intro b f hf C ha hb i
    have hn (x : F) : ‖e x‖ = ‖x‖ := by simpa [dist_zero_right] using he.dist_eq x 0
    have hc : e (f.coeffs i) = (f.map e.toRingHom).coeffs i := by fin_cases i <;> rfl
    rw [←hn,hc]
    exact h.bound b _ ((ht b f).mp hf) C ((hn W.a₄).trans_le ha) ((hn W.a₆).trans_le hb) i

end General

theorem archSectionFamily_real (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]
    (s : ℝ) (hs : 0 < s) :
    IsArchSectionFamily W s (archRealGraph W.a₄ W.a₆ s) (archRealAllowed W.a₄ W.a₆) := by
  have hg (b : {b : Bool // archRealAllowed W.a₄ W.a₆ b}) :
      archRealGraph W.a₄ W.a₆ s b.val (archRealFiber W s hs b).val.val :=
    ⟨hs,short_section_nonsingular W,b.property,archRealFiber_val W s hs b⟩
  constructor
  · intro q
    obtain ⟨b,hb⟩ := (archRealFiber_bijective W s hs).2 q
    refine ⟨b.val,⟨_,hb,hg b⟩,?_⟩
    rintro b' ⟨f,hf,_,_,ht,he⟩
    let c : {b : Bool // archRealAllowed W.a₄ W.a₆ b} := ⟨b',ht⟩
    have hc : archRealFiber W s hs c = f :=
      Subtype.ext (Subtype.ext ((archRealFiber_val W s hs c).trans he.symm))
    exact congrArg Subtype.val ((archRealFiber_bijective W s hs).1
      (show Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) (archRealFiber W s hs c) =
        Quotient.mk _ (archRealFiber W s hs b) by rw [hc,hf]; exact hb.symm))
  · exact fun b => ⟨fun h => ⟨_,hg ⟨b,h⟩⟩,fun ⟨_,h⟩ => h.2.2.1⟩
  · rintro b f ⟨_,_,ht,rfl⟩ C hA hB i
    have ha : ‖W.a₄/s^2‖ ≤ C := by
      rw [norm_div,norm_pow,Real.norm_of_nonneg hs.le,div_le_iff₀ (pow_pos hs _)]
      exact hA
    have hb : ‖W.a₆/s^3‖ ≤ C := by
      rw [norm_div,norm_pow,Real.norm_of_nonneg hs.le,div_le_iff₀ (pow_pos hs _)]
      exact hB
    cases b
    · have h := scaledIdentity_bound W s hs.ne' C ha hb i
      rw [scaledIdentity_val,Real.norm_of_nonneg hs.le] at h
      exact h
    · have hd := ht rfl
      obtain ⟨t⟩ := realRoot_triple W ((threeReal_iff W).mp hd)
      have h := t.scaledLow_bound s hs C ha hb i
      rw [t.scaledLow_val,Real.norm_of_nonneg hs.le,←t.archLeast_eq hd] at h
      exact h

theorem archSectionFamily_complex (W : WeierstrassCurve ℂ) [W.IsShortNF] [W.IsElliptic]
    (s : ℝ) (hs : 0 < s) :
    IsArchSectionFamily W s (fun b f => b = false ∧ archComplexGraph W.a₄ W.a₆ s f)
      (fun b => b = false) := by
  obtain ⟨f,hf,hq⟩ := archComplexSection_spec W s hs
  have hg : archComplexGraph W.a₄ W.a₆ s f.val.val := ⟨hs,short_section_nonsingular W,hf⟩
  constructor
  · exact fun q => ⟨false,⟨f,hq q,rfl,hg⟩,fun _ ⟨_,_,h,_⟩ => h⟩
  · exact fun _ => ⟨fun h => ⟨f,h,hg⟩,fun ⟨_,h,_⟩ => h⟩
  · rintro _ _ ⟨_,_,_,rfl⟩ C hA hB i
    have he : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_of_nonneg hs.le]
    have ha : ‖W.a₄/(s:ℂ)^2‖ ≤ C := by
      rw [norm_div,norm_pow,he,div_le_iff₀ (pow_pos hs _)]
      exact hA
    have hb : ‖W.a₆/(s:ℂ)^3‖ ≤ C := by
      rw [norm_div,norm_pow,he,div_le_iff₀ (pow_pos hs _)]
      exact hB
    have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have h := scaledIdentity_bound W _ hn C ha hb i
    rw [scaledIdentity_val,he] at h
    exact h

end SelmerRank.QuarticPoint
