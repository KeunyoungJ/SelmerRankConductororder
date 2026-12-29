import SelmerRank.WeilPairAdmissible
import SelmerRank.HigherWeilPatchVolume

/-! Finite arrival counts and an injective chart bound the stabilizer.
Indeed, the stabilizer maps into a compact union of cosets. The orbit
map is locally injective, so each fiber in this compact union is finite. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory Set NumberField Topology
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilFiniteStabilizer
open WeilPairAction WeilPairCoset HigherWeilPatchVolume

theorem compact_fiber {X Y : Type} [TopologicalSpace X] {D : Set X} (hD : IsCompact D)
    {f : X → Y} (h : ∀ x, ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ InjOn f B) (y : Y) :
    {x ∈ D | f x = y}.Finite := by
  apply hD.induction_on (p:=fun S => {x ∈ S | f x = y}.Finite)
  · simp
  · exact fun _ _ hst ht => ht.subset fun x hx => ⟨hst hx.1,hx.2⟩
  · intro S T hs ht
    apply (hs.union ht).subset
    rintro x ⟨hx,he⟩
    exact hx.imp (fun h => ⟨h,he⟩) (fun h => ⟨h,he⟩)
  · intro x _
    obtain ⟨B,hB,hx,hi⟩ := h x
    refine ⟨B,mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hx),Set.Subsingleton.finite ?_⟩
    exact fun _ ha _ hb => hi ha.1 hb.1 (ha.2.trans hb.2.symm)

variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    [TopologicalSpace G] [IsTopologicalGroup G] (v : FinitePrime K)
local notation "F" => LocalField v

theorem compact_cover (C : Chart F N G m n k d) (U : Subgroup G) (hu : IsCompact (U : Set G))
    (x : Fin d → F) (P : (Fin d → F) → Prop) (hf : Finite (arrivals v C U x P)) :
    ∃ D : Set G, IsCompact D ∧ ∀ g : G, P (C.act g⁻¹ x) → g ∈ D := by
  let I := arrivals v C U x P
  choose a _ he using fun i : I =>
    (show ∃ g, P (C.act g x) ∧ coset U g = i.val from i.property)
  let D (i : I) := (fun g => a i * g) ⁻¹' (U : Set G)
  have hc (i : I) : IsCompact (D i) := (Homeomorph.mulLeft (a i)).isCompact_preimage.mpr hu
  refine ⟨⋃ i, D i,isCompact_iUnion hc,?_⟩
  intro g hg
  let i : I := ⟨coset U g⁻¹,g⁻¹,hg,rfl⟩
  refine mem_iUnion.mpr ⟨i,?_⟩
  have ha : coset U g⁻¹ = coset U (a i) := (he i).symm
  rw [coset,coset,Quotient.eq,QuotientGroup.rightRel_apply,inv_inv] at ha
  exact ha

variable [MeasurableSpace G]

theorem finite (C : Chart F N G m n k d) (U : Subgroup G) (hu : IsCompact (U : Set G))
    (σ : (Fin 2 → F) → Fin d → F) (z : Fin 2 → F) (P : (Fin d → F) → Prop)
    (hf : Finite (arrivals v C U (σ z) P)) (hp : ∃ g, P (C.act g (σ z)))
    {μ : Measure G} {c : F}
    (h : ∀ g, Around v μ (HigherWeilPatchVolume.orbit C.act σ) c g z) :
    letI := C.action
    Finite (MulAction.stabilizer G (σ z)) := by
  let := C.action
  let f := fun g : G => C.act g⁻¹ (σ z)
  have hl (g : G) : ∃ B : Set G, IsOpen B ∧ g ∈ B ∧ InjOn f B := by
    obtain ⟨B,D,hB,_,hg,_,_,hz,H⟩ := h g
    exact ⟨B,hB,hg,fun a ha b hb he =>
      congrArg Prod.fst (H.inj (show (a,z) ∈ B ×ˢ D from ⟨ha,hz⟩)
        (show (b,z) ∈ B ×ˢ D from ⟨hb,hz⟩) he)⟩
  obtain ⟨D,hD,hg⟩ := compact_cover v C U hu (σ z) P hf
  obtain ⟨g,hp⟩ := hp
  have ht := compact_fiber hD hl (C.act g (σ z))
  let H := MulAction.stabilizer G (σ z)
  have he (a : H) : f (a.val * g⁻¹) = C.act g (σ z) := by
    unfold f
    rw [mul_inv_rev,inv_inv,C.act_mul,show C.act a.val⁻¹ (σ z) = σ z from H.inv_mem a.property]
  have := ht.to_subtype
  let k : H → {x ∈ D | f x = C.act g (σ z)} := fun a =>
    ⟨a.val * g⁻¹,hg _ (show P (f (a.val * g⁻¹)) from (he a).symm ▸ hp),he a⟩
  exact Finite.of_injective k (fun a b h => Subtype.ext (mul_right_cancel
    (show a.val * g⁻¹ = b.val * g⁻¹ from congrArg Subtype.val h)))

end SelmerRank.HigherWeilFiniteStabilizer
