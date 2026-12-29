import SelmerRank.WeilGroupCovolume
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Maps.Proper.Basic

/-! The representatives are for U ∖ B / Γ. The left rational quotient then
uses finite slices β⁻¹U and the archimedean subgroup Γ ∩ β⁻¹Uβ. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace SelmerRank.WeilBeta
variable {G A B : Type} [Group G] [Group A] [Group B]

def arch (δ : G →* A × B) : G →* A := (MonoidHom.fst A B).comp δ
def finite (δ : G →* A × B) : G →* B := (MonoidHom.snd A B).comp δ

abbrev Classes (δ : G →* A × B) (U : Subgroup B) :=
  DoubleCoset.Quotient (U : Set B) (finite δ).range

def classOf (δ : G →* A × B) (U : Subgroup B) (y : B) : Classes δ U :=
  DoubleCoset.mk U (finite δ).range y

def representative {δ : G →* A × B} {U : Subgroup B} (q : Classes δ U) : B :=
  Quotient.out q

theorem class_representative {δ : G →* A × B} {U : Subgroup B} (q : Classes δ U) :
    classOf δ U (representative q) = q := DoubleCoset.out_eq' _

def rational (δ : G →* A × B) (U : Subgroup B) (b : B) : Subgroup G :=
  U.comap ((MulAut.conj b).toMonoidHom.comp (finite δ))

def lattice (δ : G →* A × B) (U : Subgroup B) (b : B) : Subgroup A :=
  (rational δ U b).map (arch δ)

def slice (U : Subgroup B) (b : B) : Set B := (fun y => b*y) ⁻¹' (U : Set B)

variable {δ : G →* A × B} {U : Subgroup B} {β : Classes δ U → B}

theorem mem_rational (δ : G →* A × B) (U : Subgroup B) (b : B) (g : G) :
    g ∈ rational δ U b ↔ b * finite δ g * b⁻¹ ∈ U := Iff.rfl

theorem multiply {b y : B} {g : G} (hy : y ∈ slice U b) (hg : g ∈ rational δ U b) :
    finite δ g * y ∈ slice U b := by
  change b * (finite δ g * y) ∈ U
  rw [show b * (finite δ g * y) = (b * finite δ g * b⁻¹) * (b*y) by group]
  exact U.mul_mem hg hy

theorem cover (hβ : ∀ q, classOf δ U (β q) = q) (y : B) :
    ∃ q : Classes δ U, ∃ g : G, finite δ g * y ∈ slice U (β q) := by
  let q := classOf δ U y⁻¹
  obtain ⟨u,hu,_,⟨g,rfl⟩,h⟩ := DoubleCoset.eq.mp (hβ q)
  refine ⟨q,g,?_⟩
  change β q * (finite δ g * y) ∈ U
  have he : y⁻¹ = u * β q * finite δ g := h
  rw [show β q * (finite δ g * y) = u⁻¹ by
    calc
      _ = u⁻¹ * (u * β q * finite δ g) * y := by group
      _ = u⁻¹ := by rw [←he]; group]
  exact U.inv_mem hu

theorem unique (hβ : ∀ q, classOf δ U (β q) = q) (y : B) {q r : Classes δ U} {g h : G}
    (hg : finite δ g * y ∈ slice U (β q)) (hh : finite δ h * y ∈ slice U (β r)) :
    q = r ∧ h * g⁻¹ ∈ rational δ U (β q) := by
  have hu : β r * finite δ h * (finite δ g)⁻¹ * (β q)⁻¹ ∈ U := by
    rw [show β r * finite δ h * (finite δ g)⁻¹ * (β q)⁻¹ =
      (β r * (finite δ h * y)) * (β q * (finite δ g * y))⁻¹ by group]
    exact U.mul_mem hh (U.inv_mem hg)
  have e : classOf δ U (β q) = classOf δ U (β r) := by
    apply DoubleCoset.eq.mpr
    refine ⟨_,hu,_,⟨g*h⁻¹,rfl⟩,?_⟩
    rw [map_mul,map_inv]
    group
  rw [hβ,hβ] at e
  subst r
  refine ⟨rfl,?_⟩
  rw [mem_rational,map_mul,map_inv,←mul_assoc]
  exact hu

theorem disjoint (hβ : ∀ q, classOf δ U (β q) = q) :
    Pairwise (Function.onFun Disjoint (fun q => slice U (β q))) := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  intro y hy hz
  apply hqr
  exact (unique hβ y (g:=1) (h:=1) (by rw [map_one,one_mul]; exact hy)
    (by rw [map_one,one_mul]; exact hz)).1

def domain (U : Subgroup B) {ι : Type} (β : ι → B) (F : ι → Set A) : Set (A × B) :=
  ⋃ q, F q ×ˢ slice U (β q)

theorem domain_exact (hδ : Function.Injective (arch δ)) (hβ : ∀ q, classOf δ U (β q) = q)
    {F : Classes δ U → Set A}
    (hF : ∀ q x, ∃! t : lattice δ U (β q), t.val * x ∈ F q) :
    ∀ z : A × B, ∃! g, δ g * z ∈ domain U β F := by
  rintro ⟨x,y⟩
  obtain ⟨q,g,hg⟩ := cover hβ y
  obtain ⟨t,ht,hu⟩ := hF q (arch δ g * x)
  obtain ⟨a,ha,he⟩ := t.property
  refine ⟨a*g,mem_iUnion.mpr ⟨q,?_⟩,?_⟩
  · change arch δ (a*g) * x ∈ F q ∧ finite δ (a*g) * y ∈ slice U (β q)
    rw [map_mul,map_mul,mul_assoc,mul_assoc,he]
    exact ⟨ht,multiply hg ha⟩
  · intro b hb
    obtain ⟨r,hr⟩ := mem_iUnion.mp hb
    change arch δ b * x ∈ F r ∧ finite δ b * y ∈ slice U (β r) at hr
    obtain ⟨e,hb'⟩ := unique hβ y hg hr.2
    subst r
    let u : lattice δ U (β q) := ⟨arch δ (b*g⁻¹),_,hb',rfl⟩
    have hu' : u.val * (arch δ g * x) ∈ F q := by
      rw [show u.val = arch δ (b*g⁻¹) from rfl,map_mul,map_inv]
      simpa only [mul_assoc,inv_mul_cancel_left] using hr.1
    have he' : b*g⁻¹ = a := hδ ((congrArg Subtype.val (hu u hu')).trans he.symm)
    rw [←he',inv_mul_cancel_right]

variable [TopologicalSpace B] [IsTopologicalGroup B]

theorem slice_open (ho : IsOpen (U : Set B)) (b : B) : IsOpen (slice U b) :=
  ho.preimage (continuous_const.mul continuous_id)

theorem countable (δ : G →* A × B) [SecondCountableTopology B] (ho : IsOpen (U : Set B)) :
    Countable (Classes δ U) := by
  apply (disjoint (δ:=δ) (U:=U) class_representative).countable_of_isOpen_disjoint
    (fun _ => slice_open ho _)
  intro q
  exact ⟨(representative q)⁻¹,by simp [slice]⟩

variable [TopologicalSpace A] [IsTopologicalGroup A] [T1Space A] [T1Space B]

theorem lattice_discrete (δ : G →* A × B) [DiscreteTopology δ.range]
    (hc : IsCompact (U : Set B)) (b : B) : DiscreteTopology (lattice δ U b) := by
  let S := {z : A × B | z ∈ δ.range ∧ z.1 ≠ 1}
  have hs : IsClosed S := isClosed_of_subset_discrete_closed
    (show S ⊆ (δ.range : Set (A × B)) from fun _ h => h.1)
    (isDiscrete_iff_discreteTopology.mpr inferInstance) Subgroup.isClosed_of_discreteTopology
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let f (p : A × U) := (p.1, b⁻¹ * p.2.val * b)
  have hcont : Continuous f := continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
  have hcl := isClosedMap_fst_of_compactSpace _ (hs.preimage hcont)
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have he : ({1} : Set (lattice δ U b)) =
      Subtype.val ⁻¹' (Prod.fst '' (f ⁻¹' S))ᶜ := by
    ext a
    constructor
    · rintro rfl ⟨p,hp,he⟩
      exact hp.2 he
    · intro h
      by_contra h'
      have hn : a.val ≠ 1 := fun e => h' (Subtype.ext e)
      obtain ⟨g,hg,ha⟩ := a.property
      let u : U := ⟨b * finite δ g * b⁻¹,hg⟩
      apply h
      refine ⟨(a.val,u),⟨⟨g,?_⟩,hn⟩,rfl⟩
      apply Prod.ext
      · exact ha
      · change finite δ g = b⁻¹ * (b * finite δ g * b⁻¹) * b
        group
  rw [he]
  exact hcl.isOpen_compl.preimage continuous_subtype_val

end SelmerRank.WeilBeta
