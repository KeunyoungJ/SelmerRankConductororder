import SelmerRank.QuarticBodyVector

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

open MulAction

local instance bodyOrbitCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

theorem quarticBodyArchWeight_support {a : IntegralContent K}
    {Z : ℝ} {hZ : 0 < Z} {g : QuarticArchGroup K} {f : BinaryQuartic K}
    (h : quarticBodyArchWeight a Z hZ g f ≠ 0) :
    quarticShellSlice a Z (quarticBodyPair f) ∧ f.nonsingular ∧
      ∀ v : InfinitePlace K, SolubleAt (algebraMap K v.Completion) f := by
  obtain ⟨σ,b,hb⟩ := quarticBodyArchWeight_ne_zero h
  obtain ⟨hp,hw⟩ := (quarticBodyLabel_iff ..).mp hb
  let p := quarticBodyPair f
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp.1.1 v).2.2)
  obtain ⟨c,_,_,u,_,he⟩ := hw
  let s := archQuarticScale K Z
  let hs := archQuarticScale_pos K hZ
  let r := uniformArchTuple (archPairCurve p) s hs c
  have hf : quarticArchEmbedding f = (g*u) • r := by
    rw [mul_smul,show u • r = g⁻¹ • quarticArchEmbedding f from he,smul_inv_smul]
  have hh (v : InfinitePlace K) : (quarticArchEmbedding f v).nonsingular ∧
      quarticLocalSoluble (quarticArchEmbedding f v) := by
    let M := quarticProjectiveRepresentative ((g*u) v).unop
    rw [hf]
    exact ⟨((r v).normalized_transform M.val M.det_ne_zero).2.2.mpr
        (uniformArchTuple_nonsingular (archPairCurve p) s hs c v),
      (quarticLocalSoluble_transform_iff (r v) M).mpr (uniformArchFiber v _ s hs (c v)).property⟩
  let v : InfinitePlace K := Classical.choice inferInstance
  exact ⟨hp,(f.map_nonsingular (algebraMap K v.Completion)).mp (hh v).1,fun w => (hh w).2⟩

theorem quarticBodyOrbit_section (p : Pair K) [∀ v, (archPairCurve (archPairOf p) v).IsElliptic]
    (s : ℝ) (hs : 0 < s) (o : SolubleOrbits p) :
    ∃ c : ArchSectionIndex (archSignVector (archPairCurve (archPairOf p))),
    ∃ u : QuarticArchGroup K,
      u • uniformArchTuple (archPairCurve (archPairOf p)) s hs c =
        quarticArchEmbedding o.out.val.val := by
  let f := o.out.val.val
  let W := archPairCurve (archPairOf p)
  have hf : quarticBodyPair f = archPairOf p := by
    change (mixedEmbedding K o.out.val.val.normalizedA,mixedEmbedding K o.out.val.val.normalizedB) = _
    rw [o.out.val.property.1,o.out.val.property.2.1]
    rfl
  have h (v : InfinitePlace K) : quarticArchEmbedding f v ∈ quarticInvariantFiber (W v).a₄ (W v).a₆ := by
    have he := quarticBodyPair_invariants f v
    rw [hf] at he
    exact ⟨he.1,he.2,quarticArchEmbedding_nonsingular _ o.out.val.property.2.2 v⟩
  let x : ∀ v, SolubleFiber (W v) := fun v => ⟨⟨_,h v⟩,o.out.property.1.2 v⟩
  exact (uniformArchTuple_complete W s hs x).exists

theorem quarticBodyOrbit_invariants {p : Pair K} (o : SolubleOrbits p)
    (f : BinaryQuartic K) (hf : f ∈ MulAction.orbit ((PGL(Fin 2,K))ᵐᵒᵖ) o.out.val.val) :
    f ∈ quarticInvariantFiber p.val.1 p.val.2 ∧ ¬ f.projectiveRoots.Nonempty := by
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp hf
  let M := quarticProjectiveRepresentative g.unop
  have he : o.out.val.val.transform M.val = f := hg
  rw [←he]
  have hn := o.out.val.val.normalized_transform M.val M.det_ne_zero
  refine ⟨⟨hn.1.trans o.out.val.property.1,hn.2.1.trans o.out.val.property.2.1,
      hn.2.2.mpr o.out.val.property.2.2⟩,?_⟩
  rintro ⟨z,hz⟩
  exact o.out.property.2 ⟨_,(BinaryQuartic.mem_projectiveRoots_transform _ M z).mp hz⟩

theorem quarticBodyOrbit_pair {p : Pair K} (o : SolubleOrbits p)
    (f : BinaryQuartic K) (hf : f ∈ MulAction.orbit ((PGL(Fin 2,K))ᵐᵒᵖ) o.out.val.val)
    (hn : f.nonsingular) : quarticNormalizedPair f hn = p := by
  have hh := (quarticBodyOrbit_invariants o f hf).1
  exact Subtype.ext (Prod.ext hh.1 hh.2.1)

theorem quarticBodyOrbit_unique {p : Pair K} {o o' : SolubleOrbits p}
    (f : BinaryQuartic K) (h : f ∈ MulAction.orbit ((PGL(Fin 2,K))ᵐᵒᵖ) o.out.val.val)
    (h' : f ∈ MulAction.orbit ((PGL(Fin 2,K))ᵐᵒᵖ) o'.out.val.val) : o = o' := by
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (mem_orbit_trans (mem_orbit_symm.mp h') h)
  rw [← Quotient.out_eq o,← Quotient.out_eq o']
  exact Quotient.sound ⟨quarticProjectiveRepresentative g.unop,hg⟩

abbrev QuarticBodyIndex (T : Finset (Pair K)) (q : QuarticAdelicClass K) :=
  Σ p : T, Σ o : SolubleOrbits p.val, QuarticBetaIntegralPoint q o.out.val.val

def quarticBodyPointOf (T : Finset (Pair K)) (q : QuarticAdelicClass K)
    (i : QuarticBodyIndex T q) : QuarticBodyPoint q := ⟨i.2.2.val,i.2.2.property.2⟩

theorem quarticBodyPointOf_injective (T : Finset (Pair K)) (q : QuarticAdelicClass K) :
    Function.Injective (quarticBodyPointOf T q) := by
  rintro ⟨⟨p,hp⟩,o,⟨x,hx,hxi⟩⟩ ⟨⟨p',hp'⟩,o',⟨x',hx',hxi'⟩⟩ he
  have ex : x = x' := congrArg Subtype.val he
  subst x'
  have hn := (quarticBodyOrbit_invariants o x hx).1.2.2
  have ep := (quarticBodyOrbit_pair o x hx hn).symm.trans (quarticBodyOrbit_pair o' x hx' hn)
  change p = p' at ep
  subst p'
  have eo := quarticBodyOrbit_unique (o:=o) (o':=o') x hx hx'
  subst o'
  rfl

theorem quarticBodyPointOf_range (T : Finset (Pair K)) (q : QuarticAdelicClass K)
    (x : QuarticBodyPoint q) (hn : x.val.nonsingular)
    (hp : quarticNormalizedPair x.val hn ∈ T) (hel : Eligible x.val) :
    x ∈ Set.range (quarticBodyPointOf T q) := by
  let p := quarticNormalizedPair x.val hn
  let f : {f : Fiber p // Eligible f.val} := ⟨⟨x.val,rfl,rfl,hn⟩,hel⟩
  let o : SolubleOrbits p := Quotient.mk _ f
  have ho : Quotient.mk (quarticRationalOrbitSetoid Eligible) o.out =
      Quotient.mk (quarticRationalOrbitSetoid Eligible) f := Quotient.out_eq o
  obtain ⟨M,hM⟩ := Quotient.exact ho
  have hx : x.val ∈ MulAction.orbit ((PGL(Fin 2,K))ᵐᵒᵖ) o.out.val.val :=
    ⟨op (ProjGenLinGroup.mk M),(quarticProjective_smul_mk _ M).trans hM⟩
  exact ⟨⟨⟨p,hp⟩,o,⟨x.val,hx,x.property⟩⟩,rfl⟩

end SelmerRank.QuarticPoint
