import SelmerRank.WeilPairAdmissible
import SelmerRank.QuadricLocalHaar
import SelmerRank.PfaffianLocalHaar

/-! Haar mass of the set of group parameters with a prescribed arrival.
The inverse in the local orbit chart converts the right cosets of
the compact open subgroup into left translates of that subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilArrivalMeasure
open WeilPairAction WeilPairCoset

section Cosets
variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (v : FinitePrime K)
local notation "F" => LocalField v

theorem mass (C : Chart F N G m n k d) (μ : Measure G) [μ.IsMulLeftInvariant]
    (U : Subgroup G) (ho : IsOpen (U : Set G)) (P : (Fin d → F) → Prop)
    (hp : ∀ g ∈ U, ∀ x, P x → P (C.act g x)) (x : Fin d → F) :
    μ {g | P (C.act g⁻¹ x)} = (arrivals v C U x P).encard * μ U := by
  let I := arrivals v C U x P
  let S (i : I) := {g : G | coset U g⁻¹ = i.val}
  choose a ha he using fun i : I =>
    (show ∃ g, P (C.act g x) ∧ coset U g = i.val from i.property)
  have hs (i : I) : S i = (fun g => a i * g) ⁻¹' (U : Set G) := by
    ext g
    change coset U g⁻¹ = i.val ↔ a i * g ∈ U
    rw [←he i,coset,coset,Quotient.eq,QuotientGroup.rightRel_apply,inv_inv]
  have hop (i : I) : IsOpen (S i) := by
    rw [hs]
    exact ho.preimage (continuous_const.mul continuous_id)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hg hh => hij (Subtype.ext (hg.symm.trans hh))
  have : Countable I := hd.countable_of_isOpen_disjoint hop (fun i => ⟨(a i)⁻¹,by
    rw [hs]
    exact show a i * (a i)⁻¹ ∈ U by simp⟩)
  have hall : {g | P (C.act g⁻¹ x)} = ⋃ i, S i := by
    ext g
    constructor
    · intro hg
      exact mem_iUnion.mpr ⟨⟨coset U g⁻¹,g⁻¹,hg,rfl⟩,rfl⟩
    · intro hg
      obtain ⟨i,hi⟩ := mem_iUnion.mp hg
      rw [hs] at hi
      have h := hp _ (U.inv_mem (show a i * g ∈ U from hi)) _ (ha i)
      rw [←C.act_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at h
      exact h
  rw [hall,measure_iUnion hd (fun i => (hop i).measurableSet),←ENNReal.tsum_set_const]
  exact tsum_congr fun i => by rw [hs,measure_preimage_mul]

end Cosets

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

section Four
open QuadricWeilLocal QuadricLocalHaar

theorem four_stable (g : QuadricWeilGroup.GroupFour F) (hg : g ∈ groupU v) (x : Fin 20 → F) :
    localVectorIntegral v ((four F).act g x) ↔ localVectorIntegral v x := by
  obtain ⟨a,ha,hb,he⟩ := (modelFour v _).mp ((groupU v).inv_mem hg)
  rw [←inv_inv g,←he,Chart.act_project]
  exact quadricVectorTransform_localIntegral_iff v _ _ _ ha hb

theorem four_mass (x : Fin 20 → F) :
    groupHaar v {g | localVectorIntegral v ((four F).act g⁻¹ x)} =
      (arrivals v (four F) (groupU v) x (localVectorIntegral v)).encard *
      ENNReal.ofReal (representationGoodFactor (primeNorm v) 4) := by
  rw [mass v (four F) (groupHaar v) (groupU v) (groupU_open v) _
    (fun g hg y => (four_stable v g hg y).mpr),groupHaar_U]
  rfl

end Four

section Five
open PfaffianWeilLocal PfaffianLocalHaar

theorem five_stable (g : PfaffianWeilGroup.GroupFive F) (hg : g ∈ groupU v) (x : Fin 50 → F) :
    localVectorIntegral v ((five F).act g x) ↔ localVectorIntegral v x := by
  obtain ⟨a,ha,hb,he⟩ := (modelFive v _).mp ((groupU v).inv_mem hg)
  rw [←inv_inv g,←he,Chart.act_project]
  exact pfaffianVectorTransform_localIntegral_iff v _ _ _ ha hb

theorem five_mass (x : Fin 50 → F) :
    groupHaar v {g | localVectorIntegral v ((five F).act g⁻¹ x)} =
      (arrivals v (five F) (groupU v) x (localVectorIntegral v)).encard *
      ENNReal.ofReal (representationGoodFactor (primeNorm v) 5) := by
  rw [mass v (five F) (groupHaar v) (groupU v) (groupU_open v) _
    (fun g hg y => (five_stable v g hg y).mpr),groupHaar_U]
  rfl

end Five

end SelmerRank.HigherWeilArrivalMeasure
