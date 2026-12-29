import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Exact sequences of restricted products of groups, including the
integral condition on the kernel and the rational diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option Elab.async false
noncomputable section
open Filter Set
open scoped Classical Topology

namespace SelmerRank.WeilRestricted

variable {ι : Type} {N G Q : ι → Type} [∀ v, Group (N v)] [∀ v, Group (G v)] [∀ v, Group (Q v)]
variable {A : Type} [Group A]

abbrev Space (U : ∀ v, Subgroup (G v)) := RestrictedProduct G (fun v => ↑(U v)) cofinite

def integral (U : ∀ v, Subgroup (G v)) : Subgroup (Space U) where
  carrier := {g | ∀ v, g v ∈ U v}
  one_mem' := fun v => (U v).one_mem
  mul_mem' := fun h₁ h₂ v => (U v).mul_mem (h₁ v) (h₂ v)
  inv_mem' := fun h v => (U v).inv_mem (h v)

def diagonal (U : ∀ v, Subgroup (G v)) (d : ∀ v, A →* G v)
    (hd : ∀ a, ∀ᶠ v in cofinite, d v a ∈ U v) : A →* Space U where
  toFun a := RestrictedProduct.mk (fun v => d v a) (hd a)
  map_one' := RestrictedProduct.ext _ _ fun v => map_one (d v)
  map_mul' a b := RestrictedProduct.ext _ _ fun v => map_mul (d v) a b

theorem diagonal_apply (U : ∀ v, Subgroup (G v)) (d : ∀ v, A →* G v)
    (hd : ∀ a, ∀ᶠ v in cofinite, d v a ∈ U v) (a : A) (v : ι) :
    diagonal U d hd a v = d v a := rfl

def map (U : ∀ v, Subgroup (G v)) (V : ∀ v, Subgroup (Q v))
    (f : ∀ v, G v →* Q v) (hf : ∀ v, MapsTo (f v) (U v) (V v)) : Space U →* Space V where
  toFun g := RestrictedProduct.mk (fun v => f v (g v))
    (g.2.mono fun v hv => hf v hv)
  map_one' := RestrictedProduct.ext _ _ fun v => map_one (f v)
  map_mul' g h := RestrictedProduct.ext _ _ fun v => map_mul (f v) (g v) (h v)

variable (T : ∀ v, Subgroup (N v)) (U : ∀ v, Subgroup (G v)) (V : ∀ v, Subgroup (Q v))
    (i : ∀ v, N v →* G v) (p : ∀ v, G v →* Q v)
    (hi : ∀ v, MapsTo (i v) (T v) (U v)) (hp : ∀ v, MapsTo (p v) (U v) (V v))

theorem map_apply (g : Space U) (v : ι) : map U V p hp g v = p v (g v) := rfl

theorem map_injective (h : ∀ v, Function.Injective (p v)) : Function.Injective (map U V p hp) :=
  fun _ _ e => RestrictedProduct.ext _ _ fun v => h v (congrArg (fun x : Space V => x v) e)

theorem map_surjective (h : ∀ v, Function.Surjective (p v))
    (hU : ∀ v, SurjOn (p v) (U v) (V v)) : Function.Surjective (map U V p hp) := by
  intro q
  have ha (v : ι) : ∃ g, p v g = q v ∧ (q v ∈ V v → g ∈ U v) := by
    by_cases hv : q v ∈ V v
    · obtain ⟨g,hg,he⟩ := hU v hv
      exact ⟨g,he,fun _ => hg⟩
    · obtain ⟨g,hg⟩ := h v (q v)
      exact ⟨g,hg,fun h => (hv h).elim⟩
  choose g hg he using ha
  exact ⟨RestrictedProduct.mk g (q.2.mono he),RestrictedProduct.ext _ _ hg⟩

theorem map_exact (h : ∀ v, (p v).ker = (i v).range)
    (hU : ∀ v n, i v n ∈ U v → n ∈ T v) : (map U V p hp).ker = (map T U i hi).range := by
  ext g
  constructor
  · intro hg
    have hv (v : ι) : g v ∈ (i v).range := by
      rw [← h v,MonoidHom.mem_ker]
      exact congrArg (fun x : Space V => x v) (MonoidHom.mem_ker.mp hg)
    choose n hn using hv
    have he : ∀ᶠ v in cofinite, n v ∈ T v :=
      g.2.mono fun v hv => hU v (n v) (by rw [hn]; exact hv)
    exact ⟨RestrictedProduct.mk n he,RestrictedProduct.ext _ _ hn⟩
  · rintro ⟨n,rfl⟩
    rw [MonoidHom.mem_ker]
    apply RestrictedProduct.ext
    intro v
    change p v (i v (n v)) = 1
    rw [← MonoidHom.mem_ker,h]
    exact ⟨_,rfl⟩

section Topology
variable [∀ v, TopologicalSpace (G v)] [∀ v, TopologicalSpace (Q v)]

theorem integral_open (h : ∀ v, IsOpen (U v : Set (G v))) :
    IsOpen (integral U : Set (Space U)) := RestrictedProduct.isOpen_forall_mem h

theorem integral_compact (h : ∀ v, IsCompact (U v : Set (G v))) :
    IsCompact (integral U : Set (Space U)) := by
  let B := fun v => (U v : Set (G v))
  have he : Set.range (RestrictedProduct.structureMap G B cofinite) = (integral U : Set (Space U)) :=
    RestrictedProduct.range_structureMap G B
  rw [← he]
  let : ∀ v, CompactSpace (B v) := fun v => isCompact_iff_compactSpace.mp (h v)
  exact isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R:=G) (A:=B) (𝓕:=cofinite)).continuous

theorem map_continuous (h : ∀ v, Continuous (p v)) : Continuous (map U V p hp) :=
  RestrictedProduct.mapAlong_continuous G Q id tendsto_id (fun v => p v)
    (Filter.Eventually.of_forall hp) h

end Topology

section Product

def productEquiv : Space (fun v => (U v).prod (V v)) ≃* Space U × Space V where
  toFun g := (RestrictedProduct.mk (fun v => (g v).1) (g.2.mono fun _ h => h.1),
    RestrictedProduct.mk (fun v => (g v).2) (g.2.mono fun _ h => h.2))
  invFun g := RestrictedProduct.mk (fun v => (g.1 v,g.2 v)) (g.1.2.and g.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {κ : Type} (B C : κ → Type) [∀ w, Group (B w)] [∀ w, Group (C w)]

def pairEquiv :
    ((∀ w, B w × C w) × Space (fun v => (U v).prod (V v))) ≃*
      ((∀ w, B w) × Space U) × ((∀ w, C w) × Space V) where
  toFun z := ((fun w => (z.1 w).1,(productEquiv U V z.2).1),
    (fun w => (z.1 w).2,(productEquiv U V z.2).2))
  invFun z := ((fun w => (z.1.1 w,z.2.1 w)),(productEquiv U V).symm (z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Product

section Exact

def family (f : ∀ v, G v →* Q v) : (∀ v, G v) →* (∀ v, Q v) where
  toFun x v := f v (x v)
  map_one' := funext fun v => map_one (f v)
  map_mul' x y := funext fun v => map_mul (f v) (x v) (y v)

theorem family_injective (h : ∀ v, Function.Injective (p v)) :
    Function.Injective (family p) :=
  fun _ _ hxy => funext fun v => h v (congrFun hxy v)

theorem family_surjective (h : ∀ v, Function.Surjective (p v)) :
    Function.Surjective (family p) := by
  intro y
  choose x hx using fun v => h v (y v)
  exact ⟨x,funext hx⟩

theorem family_exact (h : ∀ v, (p v).ker = (i v).range) :
    (family p).ker = (family i).range := by
  ext x
  constructor
  · intro hx
    have ht (v : ι) : x v ∈ (i v).range := by
      rw [← h v,MonoidHom.mem_ker]
      exact congrFun (MonoidHom.mem_ker.mp hx) v
    choose y hy using ht
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    rw [MonoidHom.mem_ker]
    funext v
    change p v (i v (y v)) = 1
    rw [← MonoidHom.mem_ker,h]
    exact ⟨_,rfl⟩

variable {N₁ N₂ G₁ G₂ Q₁ Q₂ : Type} [Group N₁] [Group N₂]
  [Group G₁] [Group G₂] [Group Q₁] [Group Q₂]

theorem prod_exact {i₁ : N₁ →* G₁} {i₂ : N₂ →* G₂} {p₁ : G₁ →* Q₁} {p₂ : G₂ →* Q₂}
    (e₁ : p₁.ker = i₁.range) (e₂ : p₂.ker = i₂.range) :
    (p₁.prodMap p₂).ker = (i₁.prodMap i₂).range := by
  ext x
  constructor
  · intro hx
    have h₁ : x.1 ∈ i₁.range := by
      rw [← e₁,MonoidHom.mem_ker]
      exact congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
    have h₂ : x.2 ∈ i₂.range := by
      rw [← e₂,MonoidHom.mem_ker]
      exact congrArg Prod.snd (MonoidHom.mem_ker.mp hx)
    obtain ⟨y,hy⟩ := h₁
    obtain ⟨z,hz⟩ := h₂
    exact ⟨(y,z),Prod.ext hy hz⟩
  · rintro ⟨⟨y,z⟩,rfl⟩
    rw [MonoidHom.mem_ker]
    apply Prod.ext
    · change p₁ (i₁ y) = 1
      rw [← MonoidHom.mem_ker,e₁]
      exact ⟨_,rfl⟩
    · change p₂ (i₂ z) = 1
      rw [← MonoidHom.mem_ker,e₂]
      exact ⟨_,rfl⟩

end Exact

end SelmerRank.WeilRestricted
