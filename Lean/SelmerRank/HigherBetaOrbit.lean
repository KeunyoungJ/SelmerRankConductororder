import SelmerRank.AdelicOrbitDecomposition

/-! The subgroup defined by a finite adelic translate acts on the
integral points. Its archimedean image has the same orbit and stabilizer. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
set_option Elab.async false
noncomputable section
open MulAction Set
open scoped Classical
namespace SelmerRank.HigherBetaOrbit

variable {G A L X Y V : Type} [Group G] [Group A] [Group L]
  [MulAction G X] [MulAction A Y] [MulAction L V]

theorem integral_iff (φ : G →* L) (U : Subgroup L) (β : L) (j : X → V) (P : V → Prop)
    (hj : ∀ g x, j (g • x) = φ g • j x) (hP : ∀ u ∈ U, ∀ y, P (u • y) ↔ P y)
    (g : betaSubgroup φ U β) (x : X) : P (β • j (g • x)) ↔ P (β • j x) := by
  let u := β * φ g.val * β⁻¹
  have hu : u ∈ U := g.property
  change P (β • j (g.val • x)) ↔ _
  rw [hj,←mul_smul,show β * φ g.val = u * β by dsimp [u]; group,mul_smul]
  exact hP _ hu _

theorem stable_iff (P : X → Prop) (hP : ∀ g : G, ∀ x, P x → P (g • x)) (g : G) (x : X) :
    P (g • x) ↔ P x := by
  refine ⟨fun h => ?_,hP g x⟩
  simpa only [inv_smul_smul] using hP g⁻¹ _ h

section Arch
variable (Γ : Subgroup G) (φ : G →* A) (hi : Function.Injective φ)
    (j : X → Y) (hj : Function.Injective j) (he : ∀ g x, j (g • x) = φ g • j x)

def groupEquiv : Γ ≃* Γ.map φ := by
  let f : Γ →* Γ.map φ :=
    ⟨⟨fun g => ⟨φ g.val,g.val,g.property,rfl⟩,Subtype.ext (map_one _)⟩,
      fun g h => Subtype.ext (map_mul _ _ _)⟩
  refine MulEquiv.ofBijective f ⟨fun g h e => Subtype.ext (hi (congrArg Subtype.val e)),?_⟩
  rintro ⟨y,g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

theorem groupEquiv_apply (g : Γ) : (groupEquiv Γ φ hi g).val = φ g.val := rfl

include he in
theorem maps_smul (g : Γ) (x : X) : j (g • x) = groupEquiv Γ φ hi g • j x :=
  he _ _

include he in
theorem image_stable (P : X → Prop) (hP : ∀ g : Γ, ∀ x, P x → P (g • x))
    (a : Γ.map φ) : MapsTo (fun y => a • y) (j '' {x | P x}) (j '' {x | P x}) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨g,hg,ha⟩ := a.property
  exact ⟨g • x,hP ⟨g,hg⟩ x hx,by rw [he,ha]; rfl⟩

def stabEquiv (x : X) : stabilizer Γ x ≃* stabilizer (Γ.map φ) (j x) := by
  let f : stabilizer Γ x →* stabilizer (Γ.map φ) (j x) :=
    ⟨⟨fun g => ⟨groupEquiv Γ φ hi g.val,by
       rw [mem_stabilizer_iff,←maps_smul Γ φ hi j he]
       exact congrArg j g.property⟩,Subtype.ext (map_one _)⟩,
      fun g h => Subtype.ext (map_mul _ _ _)⟩
  refine MulEquiv.ofBijective f ⟨fun g h e => Subtype.ext
    ((groupEquiv Γ φ hi).injective (congrArg Subtype.val e)),?_⟩
  intro a
  obtain ⟨g,hg⟩ := (groupEquiv Γ φ hi).surjective a.val
  have h : g ∈ stabilizer Γ x := by
    apply mem_stabilizer_iff.mpr
    apply hj
    rw [maps_smul Γ φ hi j he,hg]
    exact a.property
  exact ⟨⟨g,h⟩,Subtype.ext hg⟩

def orbitEquiv (x : X) : orbit Γ x ≃ orbit (Γ.map φ) (j x) := by
  let f : orbit Γ x → orbit (Γ.map φ) (j x) := fun z => ⟨j z.val,by
    obtain ⟨g,hg⟩ := z.property
    exact ⟨groupEquiv Γ φ hi g,(maps_smul Γ φ hi j he g x).symm.trans (congrArg j hg)⟩⟩
  refine Equiv.ofBijective f ⟨fun y z e => Subtype.ext (hj (congrArg Subtype.val e)),?_⟩
  rintro ⟨y,a,ha⟩
  obtain ⟨g,rfl⟩ := (groupEquiv Γ φ hi).surjective a
  exact ⟨⟨g • x,g,rfl⟩,Subtype.ext ((maps_smul Γ φ hi j he g x).trans ha)⟩

theorem orbitEquiv_apply (x : X) (y : orbit Γ x) : (orbitEquiv Γ φ hi j hj he x y).val = j y.val :=
  rfl

end Arch

def orbitPoints (Γ : Subgroup G) (x : X) (P : X → Prop)
    (hP : ∀ g : Γ, ∀ y, P y → P (g • y)) :
    (Σ o : IntegralOrbitQuotient Γ x P, orbit Γ o.out.val) ≃ IntegralOrbitPoint (G:=G) x P := by
  let Q := IntegralOrbitQuotient Γ x P
  have hp (o : Q) (y : orbit Γ o.out.val) : P y.val := by
    obtain ⟨g,hg⟩ := y.property
    rw [←hg]
    exact hP g _ o.out.property.2
  have ho (o : Q) (y : orbit Γ o.out.val) : y.val ∈ orbit G x := by
    obtain ⟨g,hg⟩ := y.property
    obtain ⟨r,hr⟩ := o.out.property.1
    change r • x = o.out.val at hr
    refine ⟨g.val*r,?_⟩
    change (g.val*r) • x = _
    rw [mul_smul,hr]
    exact hg
  let F (y : Σ o : Q, orbit Γ o.out.val) : IntegralOrbitPoint (G:=G) x P :=
    ⟨y.2.val,ho y.1 y.2,hp y.1 y.2⟩
  have hF (o : Q) (y : orbit Γ o.out.val) :
      Quotient.mk (integralOrbitSetoid Γ x P) (F ⟨o,y⟩) = o :=
    (Quotient.sound y.property : Quotient.mk _ (F ⟨o,y⟩) = Quotient.mk _ o.out).trans
      (Quotient.out_eq o)
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨o,y⟩ ⟨p,z⟩ he
    have h := congrArg (Quotient.mk (integralOrbitSetoid Γ x P)) he
    change Quotient.mk _ (F ⟨o,y⟩) = Quotient.mk _ (F ⟨p,z⟩) at h
    rw [hF,hF] at h
    subst p
    have hy : y = z := Subtype.ext (congrArg (fun q : IntegralOrbitPoint (G:=G) x P => q.val) he)
    cases hy
    rfl
  · intro y
    let o : Q := Quotient.mk _ y
    have h : y.val ∈ orbit Γ o.out.val := Quotient.exact (Quotient.out_eq o).symm
    exact ⟨⟨o,⟨y.val,h⟩⟩,Subtype.ext rfl⟩

theorem orbitPoints_apply (Γ : Subgroup G) (x : X) (P : X → Prop)
    (hP : ∀ g : Γ, ∀ y, P y → P (g • y)) (o : IntegralOrbitQuotient Γ x P)
    (y : orbit Γ o.out.val) : (orbitPoints Γ x P hP ⟨o,y⟩).val = y.val := rfl

end SelmerRank.HigherBetaOrbit
