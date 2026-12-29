import SelmerRank.CubicWeilRight

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

open CubicNormIndex MulOpposite

abbrev ArchPGL (m : ℕ) (K : Type) [Field K] := ∀ v : InfinitePlace K, (PGL(Fin m,v.Completion))ᵐᵒᵖ

def rational : (PGL(Fin m,K))ᵐᵒᵖ →* ArchPGL m K where
  toFun g v := op (ProjGenLinGroup.map (algebraMap K v.Completion) g.unop)
  map_one' := by funext v; simp
  map_mul' g h := by funext v; simp

def pivot (k : Fin m) (G : Arch m K) : CubicWeilUnit.Space K := fun v => G v k k

omit [NumberField K] in
theorem pivot_scalar (k : Fin m) (G : Arch m K) (u : (𝓞 K)ˣ) :
    pivot k (right (GeneralLinearGroup.scalar (Fin m) (integralUnits K u)) G) =
      CubicWeilUnit.unit u * pivot k G := by
  funext v
  let a := Units.map (algebraMap K v.Completion).toMonoidHom (integralUnits K u)
  have he : GeneralLinearGroup.map (algebraMap K v.Completion)
      (GeneralLinearGroup.scalar (Fin m) (integralUnits K u)) =
      GeneralLinearGroup.scalar (Fin m) a := by
    apply GeneralLinearGroup.ext
    intro i j
    rw [GeneralLinearGroup.map_apply,GeneralLinearGroup.coe_scalar,GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
    by_cases h : i = j
    · rw [ite_eq_left h,ite_eq_left h]
      rfl
    · rw [ite_eq_right h,ite_eq_right h,map_zero]
  rw [pivot,right,he,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.mul_diagonal,mul_comm]
  rfl

def cell (k : Fin m) (p : Arch m K → ArchPGL m K) (F : Set (ArchPGL m K)) : Set (Arch m K) :=
  {G | Regular G ∧ pivot k G ∈ CubicWeilUnit.domain K ∧ p G ∈ F}

def ChartLaw (k : Fin m) (p : Arch m K → ArchPGL m K) : Prop :=
  ∀ (g : GL (Fin m) K) (G : Arch m K), Regular G → CubicWeilUnit.Regular (pivot k G) →
    CubicWeilUnit.Regular (pivot k (right g G)) →
      p (right g G) = rational (project g) * p G

omit [NumberField K] in
private theorem chartLaw_of_local (k : Fin m) (p : Arch m K → ArchPGL m K)
    (h : ∀ G : Arch m K, ∀ v : InfinitePlace K, ∀ g : GL (Fin m) v.Completion,
      g.val = Matrix.of (G v) → g.val k k ≠ 0 → p G v = project g) : ChartLaw k p := by
  intro g G hG hx hy
  funext v
  let a := GeneralLinearGroup.mkOfDetNeZero (Matrix.of (G v)) (hG v)
  let b := GeneralLinearGroup.map (algebraMap K v.Completion) g
  change p (right g G) v = op (ProjGenLinGroup.map (algebraMap K v.Completion)
    (ProjGenLinGroup.mk g)) * p G v
  rw [h _ v (a*b) rfl (hy v),h _ v a rfl (hx v),ProjGenLinGroup.map_mk,project,project,map_mul,op_mul]

theorem chartLaw₂ : ChartLaw (K:=K) 1 (fun G : Arch 2 K => (projectiveTwo G).2) := by
  apply chartLaw_of_local
  intro G v g hg hx
  have he := projective_chart_two g hx
  rw [hg] at he
  exact he

omit [NumberField K] in
theorem chartLaw₃ : ChartLaw (K:=K) 2 (fun G : Arch 3 K => (projectiveThree G).2) := by
  apply chartLaw_of_local
  intro G v g hg hx
  have he := projective_chart_three g hx
  rw [hg] at he
  exact he

theorem cell_cover {k : Fin m} {p : Arch m K → ArchPGL m K} (hp : ChartLaw k p)
    (β : Subgroup ((PGL(Fin m,K))ᵐᵒᵖ)) (A : Ideals m K)
    (hlift : ∀ (c : Cl K) (t : (PGL(Fin m,K))ᵐᵒᵖ), t ∈ β →
      ∃ d g, Arrow (dilate A c) (dilate A d) g ∧ project g = t)
    (F : Set (ArchPGL m K)) (hF : ∀ x, ∃! t : β.map rational, t.val * x ∈ F)
    (c : Cl K) (G : Arch m K) (hG : Generic k G) :
    ∃ d g, Arrow (dilate A c) (dilate A d) g ∧ right g G ∈ cell k p F := by
  obtain ⟨t,ht,_⟩ := hF (p G)
  obtain ⟨b,hb,he⟩ := t.property
  obtain ⟨d,g,hg,hp'⟩ := hlift c b hb
  obtain ⟨u,hu,_⟩ := CubicWeilUnit.domain_exact (x:=pivot k (right g G)) (hG.2 g)
  let δ := GeneralLinearGroup.scalar (Fin m) (integralUnits K u)
  refine ⟨d,g*δ,hg.mul (scalar_unit _ _),regular_right _ hG.1,?_,?_⟩
  · rw [← right_mul,pivot_scalar]
    exact hu
  · have hz : CubicWeilUnit.Regular (pivot k G) := by
      have hh := hG.2 1
      rw [right_one] at hh
      exact hh
    have hd : project (g*δ) = project g := by simp [project,δ,ProjGenLinGroup.mk_scalar]
    rw [hp (g*δ) G hG.1 hz (hG.2 _),hd,hp',he]
    exact ht


theorem cell_unique {k : Fin m} {p : Arch m K → ArchPGL m K} (hp : ChartLaw k p)
    (hi : Function.Injective (rational (m:=m) (K:=K)))
    (β : Subgroup ((PGL(Fin m,K))ᵐᵒᵖ)) (A : Ideals m K)
    (F : Set (ArchPGL m K)) (hF : ∀ x, ∃! t : β.map rational, t.val * x ∈ F)
    {c d : Cl K} {G : Arch m K} {g : GL (Fin m) K} (hg : Arrow (dilate A c) (dilate A d) g)
    (hb : project g ∈ β) (hx : G ∈ cell k p F) (hy : right g G ∈ cell k p F) :
    c = d ∧ g = 1 := by
  let : Nonempty (Fin m) := ⟨k⟩
  let t : β.map rational := ⟨rational (project g),project g,hb,rfl⟩
  have ht : t.val * p G ∈ F := by
    rw [show t.val = rational (project g) from rfl,← hp g G hx.1 hx.2.1.1 hy.2.1.1]
    exact hy.2.2
  have ht' : t = 1 := (hF (p G)).unique ht (by rw [Subgroup.coe_one,one_mul]; exact hx.2.2)
  have he : project g = 1 := hi (by rw [map_one]; exact congrArg Subtype.val ht')
  have he' : ProjGenLinGroup.mk (1 : GL (Fin m) K) = ProjGenLinGroup.mk g := by
    apply op_injective
    rw [map_one,op_one]
    exact he.symm
  obtain ⟨hcd,u,hu⟩ := lift_unique (Arrow.one _) hg he'
  rw [one_mul] at hu
  have hz : CubicWeilUnit.unit u * pivot k G ∈ CubicWeilUnit.domain K := by
    rw [← pivot_scalar,hu]
    exact hy.2.1
  have hu' : u = 1 := (CubicWeilUnit.domain_exact hx.2.1.1).unique hz
    (by rw [CubicWeilUnit.unit_one,one_mul]; exact hx.2.1)
  exact ⟨hcd,by rw [← hu,hu',map_one,map_one]⟩


theorem D₂_cover (H : Family₂ K)
    (hH : ∀ i x, ∃! t : quarticBetaArchGroup i, t.val * x ∈ H i)
    (q : QuarticAdelicClass K) (c : Cl K) (G : Arch 2 K) (hG : Generic 1 G) :
    ∃ d g, Arrow (tuple₂ q c) (tuple₂ q d) g ∧ right g G ∈ D₂ H q :=
  cell_cover chartLaw₂ (quarticBetaGroup q) (base₂ q) (lift₂ q) (H q) (hH q) c G hG

theorem D₂_unique (H : Family₂ K)
    (hH : ∀ i x, ∃! t : quarticBetaArchGroup i, t.val * x ∈ H i)
    {q q' : QuarticAdelicClass K} {c d : Cl K} {G : Arch 2 K} {g : GL (Fin 2) K}
    (hg : Arrow (tuple₂ q c) (tuple₂ q' d) g) (hx : G ∈ D₂ H q)
    (hy : right g G ∈ D₂ H q') : q = q' ∧ c = d ∧ g = 1 := by
  obtain ⟨rfl,hb⟩ := project₂ hg
  exact ⟨rfl,cell_unique chartLaw₂ quarticRationalArchMap_injective
    (quarticBetaGroup q) (base₂ q) (H q) (hH q) hg hb hx hy⟩

theorem D₃_cover (F : Family₃ K)
    (hF : ∀ i x, ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta i), t.val * x ∈ F i)
    (q : CubicAdelicClass K) (c : Cl K) (G : Arch 3 K) (hG : Generic 2 G) :
    ∃ d g, Arrow (tuple₃ q c) (tuple₃ q d) g ∧ right g G ∈ D₃ F q :=
  cell_cover chartLaw₃ (cubicBetaGroup (cubicAdelicNormalizedBeta q)) (base₃ q) (lift₃ q) (F q) (hF q) c G hG

theorem D₃_unique (F : Family₃ K)
    (hF : ∀ i x, ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta i), t.val * x ∈ F i)
    {q q' : CubicAdelicClass K} {c d : Cl K} {G : Arch 3 K} {g : GL (Fin 3) K}
    (hg : Arrow (tuple₃ q c) (tuple₃ q' d) g) (hx : G ∈ D₃ F q)
    (hy : right g G ∈ D₃ F q') : q = q' ∧ c = d ∧ g = 1 := by
  obtain ⟨rfl,hb⟩ := project₃ hg
  exact ⟨rfl,cell_unique chartLaw₃ cubicRationalArchMap_injective
    (cubicBetaGroup (cubicAdelicNormalizedBeta q)) (base₃ q) (F q) (hF q) hg hb hx hy⟩


end SelmerRank.CubicWeilUnfold
