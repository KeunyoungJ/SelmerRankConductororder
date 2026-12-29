import SelmerRank.QuarticArchKummerMass

/-! The real division classes for four are the same as the classes
for two. The finite stabilizer size uses the full four-torsion. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
open QuarticPoint
variable (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]

theorem real_double_double (P : W.toAffine.Point) :
    ∃ Q : W.toAffine.Point, 4 • Q = 2 • P := by
  have hn := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨Q,hQ⟩ := (pointOrbit_eq_zero_iff W P).mp (real_orbit_neg W h _)
    change 2 • Q = P at hQ
    exact ⟨Q,by rw [show (4:ℕ) = 2*2 by rfl,mul_nsmul,hQ]⟩
  · obtain ⟨t⟩ := realRoot_triple W h
    rcases t.orbit_cases (pointOrbit W P) with e|e
    · obtain ⟨Q,hQ⟩ := (pointOrbit_eq_zero_iff W P).mp e
      change 2 • Q = P at hQ
      exact ⟨Q,by rw [show (4:ℕ) = 2*2 by rfl,mul_nsmul,hQ]⟩
    · obtain ⟨Q,hQ⟩ := (pointOrbit_eq_iff W P t.lowPoint).mp e
      change 2 • Q = P - t.lowPoint at hQ
      have h₀ : 2 • t.lowPoint = 0 := by
        rw [two_nsmul,←neg_eq_iff_add_eq_zero,RealRootTriple.lowPoint,Affine.Point.neg_some,
          Affine.Point.some.injEq,shortPoint_negY,neg_zero]
        exact ⟨rfl,rfl⟩
      exact ⟨Q,by rw [show (4:ℕ) = 2*2 by rfl,mul_nsmul,hQ,nsmul_sub,h₀,sub_zero]⟩

theorem real_four_class (P Q : W.toAffine.Point) :
    pointOrbit W P = pointOrbit W Q ↔ ∃ R : W.toAffine.Point, 4 • R = P-Q := by
  rw [pointOrbit_eq_iff]
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨T,hT⟩ := real_double_double W R
    exact ⟨T,hT.trans hR⟩
  · rintro ⟨R,hR⟩
    exact ⟨2 • R,by change 2 • (2 • R) = _; rw [←mul_nsmul]; exact hR⟩

theorem real_four_seed :
    ∃ U : W.toAffine.Point, 2 • U ≠ 0 ∧ 4 • U = 0 := by
  have hn := isUnit_iff_ne_zero.mp (WeierstrassCurve.IsElliptic.isUnit (W := W))
  have h : ∃ a, shortRhs W a = 0 ∧ 0 < shortTangentNumerator W a ∧
      ∀ x : ℝ, a < x → 0 < shortRhs W x := by
    rcases lt_or_gt_of_ne hn with h|h
    · obtain ⟨a,ha,hd,_,_,hp⟩ := realRoot_single W h
      exact ⟨a,ha,hd,hp⟩
    · obtain ⟨t⟩ := realRoot_triple W h
      exact ⟨t.c,t.root_c,t.pos_c,t.above⟩
  obtain ⟨a,ha,hd,hp⟩ := h
  have h₀ : W.toAffine.Nonsingular a 0 :=
    (shortRhs_nonsingular_iff W a 0).mpr (by rw [ha]; norm_num)
  obtain ⟨U,hU⟩ := real_double_of_ge_root W a ha hd hp a 0 h₀ le_rfl
  change 2 • U = Affine.Point.some a 0 h₀ at hU
  refine ⟨U,by rw [hU]; exact Affine.Point.some_ne_zero h₀,?_⟩
  rw [show (4:ℕ) = 2*2 by rfl,mul_nsmul,hU,two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,
    Affine.Point.some.injEq,shortPoint_negY,neg_zero]
  exact ⟨rfl,rfl⟩

theorem real_four_injection :
    Nonempty ((Bool × Torsion W) ↪ {Q : W.toAffine.Point // 4 • Q = 0}) := by
  obtain ⟨U,hU,hu⟩ := real_four_seed W
  let f := fun b : Bool => if b then U else 0
  have hf (b : Bool) : 4 • f b = 0 := by cases b <;> simp [f,hu]
  refine ⟨⟨fun z => ⟨f z.1 + z.2.val,by
    rw [nsmul_add,hf,show (4:ℕ) = 2*2 by rfl,mul_nsmul,z.2.property,nsmul_zero,zero_add]⟩,?_⟩⟩
  rintro ⟨b,S⟩ ⟨b',T⟩ h
  have he : f b + S.val = f b' + T.val := congrArg Subtype.val h
  have h' := congrArg (fun x => 2 • x) he
  rw [nsmul_add,nsmul_add,S.property,T.property,add_zero,add_zero] at h'
  have hb : b = b' := by cases b <;> cases b' <;> simp [f,hU,hU.symm] at h' ⊢
  subst b'
  exact Prod.ext rfl (Subtype.ext (add_left_cancel he))

end SelmerRank.HigherSiegel
