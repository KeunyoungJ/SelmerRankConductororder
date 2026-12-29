import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.Lindelof

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory Set
open scoped Classical Topology Pointwise

namespace SelmerRank
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G)

theorem discreteSubgroup_small_window [DiscreteTopology Γ] :
    ∃ V : Set G, IsOpen V ∧ (1:G)∈V ∧
      ∀ a b : G,a∈V→b∈V→∀ γ : Γ,(γ:G)*a=b→γ=1 := by
  have h₀ : IsOpen ({1} : Set Γ) := isOpen_discrete _
  obtain ⟨U,hU,hUeq⟩ := isOpen_induced_iff.mp h₀
  have hU₁ : (1:G)∈U := by
    have h : (1:Γ)∈({1}:Set Γ) := by simp
    rw [←hUeq] at h
    exact h
  obtain ⟨W,hWo,hW,hWW⟩ := exists_open_nhds_one_mul_subset (hU.mem_nhds hU₁)
  let V := W∩W⁻¹
  have hV : IsOpen V := hWo.inter hWo.inv
  have hV₁ : (1:G)∈V := ⟨hW,by simpa using hW⟩
  refine ⟨V,hV,hV₁,?_⟩
  intro a b ha hb γ hγ
  have hγU : (γ:G)∈U := by
    apply hWW
    have ha' : a⁻¹∈W := ha.2
    exact ⟨b,hb.1,a⁻¹,ha',by change b*a⁻¹=(γ:G); rw [←hγ,mul_assoc,mul_inv_cancel,mul_one]⟩
  have h : γ∈({1}:Set Γ) := by
    rw [←hUeq]
    exact hγU
  exact h

theorem discreteSubgroup_countable_windows [DiscreteTopology Γ] [SecondCountableTopology G] :
    ∃ U : ℕ→Set G,(∀ n,IsOpen (U n)) ∧ (⋃ n,U n)=Set.univ ∧
      (∀ n a b,a∈U n→b∈U n→∀ γ : Γ,(γ:G)*a=b→γ=1) := by
  obtain ⟨V,hV,h1,hsep⟩ := discreteSubgroup_small_window Γ
  let W (x : G) := (fun a : G=>a*x) '' V
  have hW (x : G) : IsOpen (W x) := (Homeomorph.mulRight x).isOpenMap _ hV
  have hcov : (Set.univ:Set G)⊆⋃ x,W x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,1,h1,one_mul x⟩
  obtain ⟨u,hu⟩ := isLindelof_univ.indexed_countable_subcover W hW hcov
  refine ⟨fun n=>W (u n),fun n=>hW _,Set.Subset.antisymm (Set.subset_univ _) hu,?_⟩
  rintro n a b ⟨a',ha',rfl⟩ ⟨b',hb',rfl⟩ γ hγ
  apply hsep a' b' ha' hb' γ
  exact mul_right_cancel (by simpa only [mul_assoc] using hγ)

variable (U : ℕ→Set G)

/-- All points whose orbit meets `U n`. -/
def subgroupSaturation (n : ℕ) : Set G :=
  {x | ∃ γ : Γ,(γ:G)*x∈U n}

theorem subgroupSaturation_isOpen (hU : ∀ n,IsOpen (U n)) (n : ℕ) :
    IsOpen (subgroupSaturation Γ U n) := by
  have he : subgroupSaturation Γ U n=⋃ γ : Γ,(fun x=> (γ:G)*x) ⁻¹' U n := by
    ext x
    simp [subgroupSaturation]
  rw [he]
  exact isOpen_iUnion fun γ=>(hU n).preimage (continuous_const.mul continuous_id)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem subgroupSaturation_mul_iff (n : ℕ) (γ : Γ) (x : G) :
    (γ:G)*x∈subgroupSaturation Γ U n ↔ x∈subgroupSaturation Γ U n := by
  constructor
  · rintro ⟨δ,hδ⟩
    exact ⟨δ*γ,by simpa only [Subgroup.coe_mul,mul_assoc] using hδ⟩
  · rintro ⟨δ,hδ⟩
    refine ⟨δ*γ⁻¹,?_⟩
    rw [show ((δ*γ⁻¹ : Γ):G)*((γ:G)*x)=(δ:G)*x by
      simp only [Subgroup.coe_mul,Subgroup.coe_inv]; group]
    exact hδ
/-- Representatives in `U n` whose orbit misses all earlier charts. -/
def subgroupFirstWindow (n : ℕ) : Set G :=
  U n \ ⋃ m : {m : ℕ // m<n}, subgroupSaturation Γ U m.val

def subgroupFundamentalSet : Set G :=
  ⋃ n,subgroupFirstWindow Γ U n

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem subgroupFirstWindow_unique (hsep : ∀ n a b,a∈U n→b∈U n→∀ γ : Γ,(γ:G)*a=b→γ=1)
    (x : G) (γ δ : Γ) (m n : ℕ)
    (hγ : (γ:G)*x∈subgroupFirstWindow Γ U m)
    (hδ : (δ:G)*x∈subgroupFirstWindow Γ U n) : γ=δ := by
  have hsγ : x∈subgroupSaturation Γ U m := ⟨γ,hγ.1⟩
  have hsδ : x∈subgroupSaturation Γ U n := ⟨δ,hδ.1⟩
  have hmn : m=n := by
    apply le_antisymm
    · by_contra! he
      apply hγ.2
      exact Set.mem_iUnion.mpr ⟨⟨n,he⟩,(subgroupSaturation_mul_iff Γ U n γ x).mpr hsδ⟩
    · by_contra! he
      apply hδ.2
      exact Set.mem_iUnion.mpr ⟨⟨m,he⟩,(subgroupSaturation_mul_iff Γ U m δ x).mpr hsγ⟩
  subst n
  have he := hsep m ((γ:G)*x) ((δ:G)*x) hγ.1 hδ.1 (δ*γ⁻¹) (by
    change ((δ:G)*(γ:G)⁻¹)*((γ:G)*x)=(δ:G)*x
    group)
  have he' := congrArg (fun t : Γ=>t*γ) he
  simpa only [mul_assoc,inv_mul_cancel,mul_one,one_mul] using he'.symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem subgroupFundamentalSet_existsUnique
    (hcov : (⋃ n,U n)=Set.univ)
    (hsep : ∀ n a b,a∈U n→b∈U n→∀ γ : Γ,(γ:G)*a=b→γ=1) (x : G) :
    ∃! γ : Γ,(γ:G)*x∈subgroupFundamentalSet Γ U := by
  have hex : ∃ n,x∈subgroupSaturation Γ U n := by
    have h : x∈⋃ n,U n := by rw [hcov]; exact Set.mem_univ _
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact ⟨n,1,by simpa only [Subgroup.coe_one,one_mul] using hn⟩
  let n := Nat.find hex
  obtain ⟨γ,hγ⟩ := Nat.find_spec hex
  have hγ' : (γ:G)*x∈subgroupFirstWindow Γ U n := by
    refine ⟨hγ,?_⟩
    intro h
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
    have hm' := (subgroupSaturation_mul_iff Γ U m.val γ x).mp hm
    exact (not_lt_of_ge (Nat.find_min' hex hm')) m.property
  refine ⟨γ,Set.mem_iUnion.mpr ⟨n,hγ'⟩,?_⟩
  intro δ hδ
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hδ
  exact subgroupFirstWindow_unique Γ U hsep x δ γ m n hm hγ'

theorem subgroupFundamentalSet_measurable [MeasurableSpace G] [BorelSpace G] (hU : ∀ n,IsOpen (U n)) :
    MeasurableSet (subgroupFundamentalSet Γ U) :=
  MeasurableSet.iUnion fun n=>(hU n).measurableSet.diff
    ((isOpen_iUnion fun m : {m : ℕ // m<n}=>subgroupSaturation_isOpen Γ U hU m.val).measurableSet)

/-- A discrete subgroup of a second-countable topological group admits
an actual Borel fundamental domain for every measure. -/
theorem discreteSubgroup_fundamentalDomain [DiscreteTopology Γ] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) :
    ∃ F : Set G,MeasurableSet F ∧ IsFundamentalDomain Γ F μ := by
  obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows Γ
  have hm := subgroupFundamentalSet_measurable Γ U hU
  refine ⟨subgroupFundamentalSet Γ U,hm,IsFundamentalDomain.mk' hm.nullMeasurableSet ?_⟩
  exact subgroupFundamentalSet_existsUnique Γ U hcov hsep

end SelmerRank
