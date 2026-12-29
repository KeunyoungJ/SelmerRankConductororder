import SelmerRank.QuarticRealRoots
import SelmerRank.QuarticRealDoubling

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical MatrixGroups BigOperators ENNReal

namespace SelmerRank.QuarticPoint

section General
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem pointOrbit_surjective : Function.Surjective (pointOrbit W) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ f =>
    obtain ⟨P,g,hg⟩ := solubleFiber_normalForm W f
    refine ⟨P,Eq.symm ?_⟩
    exact Quotient.sound ⟨g,hg⟩

theorem pointOrbit_eq_zero_iff (P : W.toAffine.Point) :
    pointOrbit W P = pointOrbit W 0 ↔ P ∈ (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range := by
  rw [pointOrbit_eq_iff,sub_zero]

theorem algebraicallyClosed_orbit [IsAlgClosed F] (q : SolubleOrbit W) : q = pointOrbit W 0 := by
  obtain ⟨P,rfl⟩ := pointOrbit_surjective W q
  exact (pointOrbit_eq_zero_iff W P).mpr (geometric_doubling_surjective W P)

theorem algebraicallyClosed_orbit_card [IsAlgClosed F] : Nat.card (SolubleOrbit W) = 1 := by
  let : Unique (SolubleOrbit W) := ⟨⟨pointOrbit W 0⟩,algebraicallyClosed_orbit W⟩
  exact Nat.card_unique

theorem algebraicallyClosed_torsion_card [IsAlgClosed F] : Nat.card (Torsion W) = 4 := by
  rw [torsion_card_from_roots,cubicRootsPoly_card W.a₄ W.a₆ (canonical_nonsingular W)]

theorem solubleOrbit_mass_of_cards (n t : ℕ) (hn : n ≠ 0)
    (hq : Nat.card (SolubleOrbit W) = n) (ht : Nat.card (Torsion W) = t) :
    Finite (SolubleOrbit W) ∧
    (∑ᶠ o : SolubleOrbit W,
      (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ o.out.val.val)) = (n:ℝ)/t := by
  let hfin : Finite (SolubleOrbit W) := Nat.finite_of_card_ne_zero (hq.trans_ne hn)
  let : Finite (DivisionQuotient W.toAffine.Point 2) := Finite.of_equiv _ (solubleOrbitEquiv W)
  refine ⟨hfin,?_⟩
  rw [solubleOrbit_mass,←Nat.card_congr (solubleOrbitEquiv W),hq,ht]

omit [W.IsShortNF] [W.IsElliptic] in
theorem solubleOrbit_mass_ennreal [Finite (SolubleOrbit W)] :
    (∑' o : SolubleOrbit W,
      (Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ o.out.val.val):ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (∑ᶠ o : SolubleOrbit W,
        (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ o.out.val.val)) := by
  let : Fintype (SolubleOrbit W) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_congr rfl
  intro o _
  let T := MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ o.out.val.val
  let : Finite T := (quarticProjectiveStabilizer_bound _ o.out.val.property.2.2).1
  have hpos : (0:ℝ) < Nat.card T := by exact_mod_cast Nat.card_pos (α:=T)
  rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

end General

theorem solubleOrbit_mass_complex (W : WeierstrassCurve ℂ) [W.IsShortNF] [W.IsElliptic] :
    Finite (SolubleOrbit W) ∧
    (∑ᶠ o : SolubleOrbit W,
      (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,ℂ))ᵐᵒᵖ o.out.val.val)) = 1/4 := by
  simpa using solubleOrbit_mass_of_cards W 1 4 (by decide)
    (algebraicallyClosed_orbit_card W) (algebraicallyClosed_torsion_card W)

theorem solubleOrbit_mass_complex_ennreal (W : WeierstrassCurve ℂ) [W.IsShortNF] [W.IsElliptic] :
    (∑' o : SolubleOrbit W,
      (Nat.card (MulAction.stabilizer (PGL(Fin 2,ℂ))ᵐᵒᵖ o.out.val.val):ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (1/4) := by
  obtain ⟨hfin,he⟩ := solubleOrbit_mass_complex W
  rw [solubleOrbit_mass_ennreal,he]

section Real
variable (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]

theorem real_orbit_neg (hn : W.Δ < 0) (q : SolubleOrbit W) : q = pointOrbit W 0 := by
  obtain ⟨a,ha,hd,_,hl,hp⟩ := realRoot_single W hn
  obtain ⟨P,rfl⟩ := pointOrbit_surjective W q
  cases P with
  | zero => rfl
  | some x y h =>
    apply (pointOrbit_eq_zero_iff W _).mpr
    exact real_double_of_ge_root W a ha hd hp x y h
      (hl x ((shortPoint_equation W x y h).symm.trans_ge (sq_nonneg y)))

theorem real_orbit_card_neg (hn : W.Δ < 0) : Nat.card (SolubleOrbit W) = 1 := by
  let : Unique (SolubleOrbit W) := ⟨⟨pointOrbit W 0⟩,real_orbit_neg W hn⟩
  exact Nat.card_unique

namespace RealRootTriple
variable {W} (t : RealRootTriple W)

def lowPoint : W.toAffine.Point :=
  Affine.Point.some t.a 0 ((shortRhs_nonsingular_iff W t.a 0).mpr (by rw [t.root_a]; norm_num))

theorem lowPoint_model : pointModel W t.lowPoint = pointQuartic W.a₄ t.a 0 := rfl

theorem pointOrbit_iff (x y : ℝ) (h : W.toAffine.Nonsingular x y) :
    pointOrbit W (Affine.Point.some x y h) = pointOrbit W 0 ↔ t.c ≤ x := by
  rw [pointOrbit_eq_zero_iff]
  exact ⟨real_double_x_ge_root W _ t.root_c x y h,
    real_double_of_ge_root W _ t.root_c t.pos_c t.above x y h⟩

theorem lowPoint_ne : pointOrbit W t.lowPoint ≠ pointOrbit W 0 :=
  fun he => (t.ab.trans t.bc).not_ge ((t.pointOrbit_iff t.a 0 _).mp he)

theorem pointOrbit_of_lt (x y : ℝ) (h : W.toAffine.Nonsingular x y) (hx : x < t.c) :
    pointOrbit W (Affine.Point.some x y h) = pointOrbit W t.lowPoint := by
  by_cases he : x = t.a
  · subst x
    have hy := shortPoint_equation W t.a y h
    rw [t.root_a,sq_eq_zero_iff] at hy
    subst y
    rfl
  have hb := t.below x hx ((shortPoint_equation W x y h).symm.trans_ge (sq_nonneg y))
  have ha : W.toAffine.Nonsingular t.a 0 :=
    (shortRhs_nonsingular_iff W t.a 0).mpr (by rw [t.root_a]; norm_num)
  have ht : -t.lowPoint = t.lowPoint := by
    unfold lowPoint
    rw [Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY,neg_zero]
    exact ⟨rfl,rfl⟩
  rw [pointOrbit_eq_iff,sub_eq_add_neg,ht]
  obtain ⟨hz,hz'⟩ := shortPoint_add_formula W x y t.a 0 h ha he
  unfold lowPoint
  rw [hz']
  apply real_double_of_ge_root W _ t.root_c t.pos_c t.above _ _ hz
  linarith [sq_nonneg ((y-0)/(x-t.a)),t.sum]

theorem orbit_cases (q : SolubleOrbit W) :
    q = pointOrbit W 0 ∨ q = pointOrbit W t.lowPoint := by
  obtain ⟨P,rfl⟩ := pointOrbit_surjective W q
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    rcases lt_or_ge x t.c with hx|hx
    · exact Or.inr (t.pointOrbit_of_lt x y h hx)
    · exact Or.inl ((t.pointOrbit_iff x y h).mpr hx)

def orbitEquiv : Bool ≃ SolubleOrbit W := by
  let f (b : Bool) := if b then pointOrbit W t.lowPoint else pointOrbit W 0
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro b b'
    cases b <;> cases b' <;> simp [f,t.lowPoint_ne,t.lowPoint_ne.symm]
  · intro q
    rcases t.orbit_cases q with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩

end RealRootTriple

theorem real_orbit_card_pos (hp : 0 < W.Δ) : Nat.card (SolubleOrbit W) = 2 := by
  obtain ⟨t⟩ := realRoot_triple W hp
  rw [←Nat.card_congr t.orbitEquiv]
  simp

theorem solubleOrbit_mass_real :
    Finite (SolubleOrbit W) ∧
    (∑ᶠ o : SolubleOrbit W,
      (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,ℝ))ᵐᵒᵖ o.out.val.val)) = 1/2 := by
  have hn := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))
  rcases lt_or_gt_of_ne hn with h|h
  · simpa using solubleOrbit_mass_of_cards W 1 2 (by decide)
      (real_orbit_card_neg W h) (torsion_card_real_neg W h)
  · have he := solubleOrbit_mass_of_cards W 2 4 (by decide)
      (real_orbit_card_pos W h) (torsion_card_real_pos W h)
    norm_num at he ⊢
    exact he

theorem solubleOrbit_mass_real_ennreal :
    (∑' o : SolubleOrbit W,
      (Nat.card (MulAction.stabilizer (PGL(Fin 2,ℝ))ᵐᵒᵖ o.out.val.val):ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (1/2) := by
  obtain ⟨hfin,he⟩ := solubleOrbit_mass_real W
  rw [solubleOrbit_mass_ennreal,he]

end Real
end SelmerRank.QuarticPoint
