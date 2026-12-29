import SelmerRank.HigherOrrResidual
import SelmerRank.HigherOrrProjection

/-! Compact residual factors and their images in the dual projective group.
The larger compact set controls every discrete diagonal conjugate. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups Pointwise
namespace SelmerRank.HigherSiegel
open HigherUnipotent
attribute [local instance] QuarticPGLChart.completionNormed QuarticArchChart.completionProper
variable {K : Type} [Field K] [NumberField K] {m n k s : ℕ} {a b : ℤ}
    (h : ((m+1:ℕ):ℤ)*k*a+((n+1:ℕ):ℤ)*b=0)
local notation "H" => (fun v : InfinitePlace K => Ker (InfinitePlace.Completion v) (m+1) (n+1) k ⧸ Center (InfinitePlace.Completion v) h)
local notation "π" => (fun v : InfinitePlace K => MonoidHom.comp
  (QuotientGroup.mk' (Center (InfinitePlace.Completion v) h)) (dualKer (m+1) (n+1) k))

def orrLower : Subgroup (∀ v, H v) :=
  Subgroup.pi Set.univ (fun v => (lowerPair _ _ _ _).map (π v))

def orrCompact (O : OrrBlock K m s) (P : OrrBlock K n s) : Subgroup (∀ v, H v) :=
  Subgroup.pi Set.univ (fun v => (blockGroup (O.C v) (P.C v)).map (π v))

theorem orr_compact (O : OrrBlock K m s) (P : OrrBlock K n s) :
    IsCompact (orrCompact h O P : Set (∀ v, H v)) :=
  isCompact_univ_pi fun v => (block_group_compact _ _ (O.compactC v) (P.compactC v)).image
    (QuotientGroup.continuous_mk.comp dualKer_continuous)

def orrImage (A : Set (ArchBlock K m)) (B : Set (ArchBlock K n)) : Set (∀ v, H v) :=
  {g | ∃ x ∈ A, ∃ y ∈ B, ∃ (hx : ∀ v, GeneralLinearGroup.det (x v) = 1)
    (hy : ∀ v, GeneralLinearGroup.det (y v) = 1), ∀ v, g v = π v (make _ _ (hx v) (hy v))}

omit [NumberField K] in
theorem orr_image_compact (A : Set (ArchBlock K m)) (B : Set (ArchBlock K n))
    (hA : IsCompact A) (hB : IsCompact B)
    (hx : ∀ x ∈ A, ∀ v, GeneralLinearGroup.det (x v) = 1)
    (hy : ∀ y ∈ B, ∀ v, GeneralLinearGroup.det (y v) = 1) :
    IsCompact (orrImage h A B) := by
  let f (z : A × B) := fun v => π v (make _ _ (hx _ z.1.property v) (hy _ z.2.property v))
  have hc : Continuous f := by
    apply continuous_pi
    intro v
    apply (QuotientGroup.continuous_mk.comp dualKer_continuous).comp
    exact ((continuous_apply v).comp continuous_fst.subtype_val).prodMk
      ((continuous_apply v).comp continuous_snd.subtype_val) |>.subtype_mk _
  have e : orrImage h A B = Set.range f := by
    ext g
    constructor
    · rintro ⟨x,hx',y,hy',_,_,e⟩
      exact ⟨(⟨x,hx'⟩,⟨y,hy'⟩),funext fun v => (e v).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,z.1.property,_,z.2.property,_,_,fun _ => rfl⟩
  rw [e]
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  exact isCompact_range hc

theorem orr_conjugate_bound (O : OrrBlock K m s) (hs : m+1 ∣ s) :
    ∃ A : Set (ArchBlock K m), IsCompact A ∧
      (∀ x ∈ A, ∀ v, GeneralLinearGroup.det (x v) = 1) ∧
      ∀ x ∈ residualBox O, ∀ u : Fin m → ℕ,
        (fun v => (torus v s u)⁻¹ * x v * torus v s u) ∈ A := by
  have hh (v : InfinitePlace K) := special_box_bound _ ((residual_compact O).image (continuous_apply v))
    (fun g hg => by
      obtain ⟨x,hx,rfl⟩ := hg
      exact (residual_lower O hs x hx v).2)
  choose R hR using hh
  refine ⟨Set.pi Set.univ (fun v => specialBox _ _ (R v)),
    isCompact_univ_pi (fun v => special_box_compact _),fun x hx v => (hx v (mem_univ _)).1,?_⟩
  intro x hx u v _
  have h' := residual_lower O hs x hx v
  refine ⟨?_,lower_contract v s u _ h'.1 _ (hR v ⟨x,hx,rfl⟩).2⟩
  rw [map_mul,map_mul,map_inv,h'.2,torus_det _ _ hs,inv_one,mul_one,mul_one]

theorem orr_image_lower (O : OrrBlock K m s) (P : OrrBlock K n s) (hs : m+1 ∣ s) (ht : n+1 ∣ s) :
    orrImage h (residualBox O) (residualBox P) ⊆ (orrLower (K:=K) h : Set (∀ v, H v)) := by
  rintro z ⟨x,hx,y,hy,dx,dy,e⟩ v _
  exact ⟨make _ _ (dx v) (dy v),⟨(residual_lower O hs x hx v).1,(residual_lower P ht y hy v).1⟩,(e v).symm⟩

theorem orr_conjugate_image (O : OrrBlock K m s) (P : OrrBlock K n s)
    (hs : m+1 ∣ s) (ht : n+1 ∣ s) :
    ∃ M : Set (∀ v, H v), IsCompact M ∧ ∀ u : Fin m → ℕ, ∀ w : Fin n → ℕ,
      ∀ z ∈ orrImage h (residualBox O) (residualBox P),
      let t := fun v => π v (make (torus v s u) (torus v s w) (torus_det _ _ hs _) (torus_det _ _ ht _))
      t⁻¹ * z * t ∈ M := by
  obtain ⟨A,hA,hx,ha⟩ := orr_conjugate_bound O hs
  obtain ⟨B,hB,hy,hb⟩ := orr_conjugate_bound P ht
  refine ⟨orrImage h A B,orr_image_compact h A B hA hB hx hy,?_⟩
  rintro u w z ⟨x,hx',y,hy',dx,dy,e⟩
  refine ⟨_,ha x hx' u,_,hb y hy' w,hx _ (ha x hx' u),hy _ (hb y hy' w),fun v => ?_⟩
  dsimp only
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,e v,←map_inv,←map_mul,←map_mul]
  rfl

theorem orr_torus_commutes (O : OrrBlock K m s) (P : OrrBlock K n s)
    (hs : m+1 ∣ s) (ht : n+1 ∣ s) (u : Fin m → ℕ) (w : Fin n → ℕ)
    (g : ∀ v, H v) (hg : g ∈ orrLower h) (hc : g ∈ orrCompact h O P) :
    Commute (fun v => π v (make (torus v s u) (torus v s w) (torus_det _ _ hs _) (torus_det _ _ ht _))) g := by
  funext v
  exact dual_projection_commutes h (O.C v) (P.C v)
    (fun x hx i j => by rw [←norm_eq_zero,O.unitary v x hx,norm_eq_zero])
    (fun x hx i j => by rw [←norm_eq_zero,P.unitary v x hx,norm_eq_zero])
    _ _ _ _ (torus_det _ _ hs _) (torus_det _ _ ht _) _ (hg v (mem_univ _)) (hc v (mem_univ _))

omit [NumberField K] in
theorem orr_torus_lower (hs : m+1 ∣ s) (ht : n+1 ∣ s) (u : Fin m → ℕ) (w : Fin n → ℕ) :
    (fun v => π v (make (torus v s u) (torus v s w) (torus_det _ _ hs _) (torus_det _ _ ht _))) ∈ orrLower h := by
  intro v _
  exact ⟨_,⟨lower_diagonal _ (fun _ => power_ne _ _),lower_diagonal _ (fun _ => power_ne _ _)⟩,rfl⟩

end SelmerRank.HigherSiegel
