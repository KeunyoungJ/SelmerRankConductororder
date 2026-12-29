import SelmerRank.QuadricWeilTopology
import SelmerRank.WeilBorelChoice

/-! Local Borel sections with a pivot in the second (weight one)
matrix. Integral quotient points have integral lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
noncomputable section
open Matrix NumberField Filter Set MeasureTheory TopologicalSpace
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.QuadricWeilSection
open QuadricWeilGroup QuadricWeilLocal QuadricWeilTopology QuadricWeilAdeles
open PfaffianWeilLocal (ordinary mem_ordinary)
open PfaffianWeilTopology (standard_group)

variable {F : Type} [Field F]

def entry (h : Kernel F) (i j : Fin 4) : F := h.val.2.val i j

theorem central_entry (h : Kernel F) (t : Fˣ) (i j : Fin 4) :
    entry (h * central t) i j = entry h i j * t := by
  change (h.val.2 * GeneralLinearGroup.scalar (Fin 4) (t^(1:ℤ))).val i j = _
  rw [zpow_one,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.mul_diagonal]
  rfl

theorem entry_continuous [TopologicalSpace F] (i j : Fin 4) :
    Continuous (fun h : Kernel F => entry h i j) := by
  have h : Continuous (fun h : Kernel F => h.val.2.val) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (continuous_apply j).comp ((continuous_apply i).comp h)

theorem normalized_unique (i j : Fin 4) {a b : Kernel F}
    (ha : entry a i j = 1) (hb : entry b i j = 1) (he : project a = project b) : a = b := by
  have h : a⁻¹*b ∈ (central (F:=F)).range := by
    rw [← project_ker,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  obtain ⟨t,ht⟩ := h
  have e : b = a * central t := by rw [ht,mul_inv_cancel_left]
  rw [e,central_entry,ha,one_mul] at hb
  have et : t = 1 := Units.ext hb
  rw [e,et,map_one,mul_one]

theorem normalized_exists (q : GroupFour F) :
    ∃ (p : Fin 4 × Fin 4) (h : Kernel F), project h = q ∧ entry h p.1 p.2 = 1 := by
  obtain ⟨h,rfl⟩ := project_surjective q
  have hn : ∃ i j, entry h i j ≠ 0 := by
    by_contra! hx
    exact h.val.2.ne_zero (Matrix.ext hx)
  obtain ⟨i,j,hij⟩ := hn
  let t := Units.mk0 _ hij
  refine ⟨(i,j),h * central t⁻¹,by rw [map_mul,project_central,mul_one],?_⟩
  rw [central_entry,Units.val_inv_eq_inv_val]
  exact mul_inv_cancel₀ hij

section Borel

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F]

local instance kernelMeasurable : MeasurableSpace (Kernel F) := borel _
local instance kernelBorel : BorelSpace (Kernel F) := ⟨rfl⟩

theorem section_in {R : Set (Kernel F)} (hR : MeasurableSet R)
    (h : ∀ q : GroupFour F, ∃ (p : Fin 4 × Fin 4) (x : Kernel F),
      project x = q ∧ entry x p.1 p.2 = 1 ∧ x ∈ R) :
    ∃ s : GroupFour F → Kernel F, Measurable s ∧ (∀ q, project (s q) = q) ∧ ∀ q, s q ∈ R := by
  let : StandardBorelSpace (Kernel F) := standard_group _
  let S (p : Fin 4 × Fin 4) := {x : Kernel F | entry x p.1 p.2 = 1} ∩ R
  have hm (p : Fin 4 × Fin 4) : MeasurableSet (S p) :=
    (isClosed_eq (entry_continuous _ _) continuous_const).measurableSet.inter hR
  have hi (p : Fin 4 × Fin 4) : InjOn project (S p) :=
    fun _ hx _ hy he => normalized_unique p.1 p.2 hx.1 hy.1 he
  have hc (q : GroupFour F) : ∃ p, q ∈ project '' S p := by
    obtain ⟨p,x,hx,he,hr⟩ := h q
    exact ⟨p,x,⟨he,hr⟩,hx⟩
  have hp : Measurable (project (F:=F)) := QuotientGroup.continuous_mk.measurable
  obtain ⟨s,hs,he,hr⟩ := WeilBorelChoice.selector hp S hm hi hc
  exact ⟨s,hs,he,fun q => ((hr q).choose_spec).2⟩

theorem section_all : ∃ s : GroupFour F → Kernel F, Measurable s ∧ ∀ q, project (s q) = q := by
  have hc (q : GroupFour F) : ∃ (p : Fin 4 × Fin 4) (x : Kernel F),
      project x = q ∧ entry x p.1 p.2 = 1 ∧ x ∈ (univ : Set (Kernel F)) := by
    obtain ⟨p,x,hx,he⟩ := normalized_exists q
    exact ⟨p,x,hx,he,mem_univ x⟩
  obtain ⟨s,hs,he,_⟩ := section_in MeasurableSet.univ hc
  exact ⟨s,hs,he⟩

end Borel

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem integral_pivot {g : GL (Fin 4) (LocalField v)} (hg : g ∈ ordinary v 4) :
    ∃ j : Fin 4, localValuation v (g.val 0 j) = 1 := by
  by_contra! h
  have h₁ := ((mem_ordinary v g).mp hg).1
  have h₂ := ((mem_ordinary v g⁻¹).mp ((ordinary v 4).inv_mem hg)).1
  have hh : localValuation v ((g.val * (g⁻¹).val) 0 0) < 1 := by
    rw [Matrix.mul_apply]
    apply (localValuation v).map_sum_lt one_ne_zero
    intro j _
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (h₂ j 0)) (lt_of_le_of_ne (h₁ 0 j) (h j))
  rw [← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_apply_eq,map_one] at hh
  exact lt_irrefl _ hh

theorem integral_normalized (q : GroupFour (LocalField v)) (hq : q ∈ groupU v) :
    ∃ (p : Fin 4 × Fin 4) (x : Kernel (LocalField v)),
      project x = q ∧ entry x p.1 p.2 = 1 ∧ x ∈ kerU v := by
  obtain ⟨h,hh,rfl⟩ := hq
  obtain ⟨j,hj⟩ := integral_pivot v (g:=h.val.2) hh.2
  have hn : entry h 0 j ≠ 0 := (localValuation v).ne_zero_iff.mp (hj.trans_ne one_ne_zero)
  let t := Units.mk0 _ hn
  have ht : t ∈ PfaffianWeilLocal.unit v := hj
  refine ⟨(0,j),h * central t⁻¹,by rw [map_mul,project_central,mul_one],?_,
    (kerU v).mul_mem hh ((central_integral v _).mpr ((PfaffianWeilLocal.unit v).inv_mem ht))⟩
  rw [central_entry,Units.val_inv_eq_inv_val]
  exact mul_inv_cancel₀ hn

attribute [local instance] kernelMeasurable kernelBorel

theorem section_integral :
    ∃ s : GroupFour (LocalField v) → Kernel (LocalField v), Measurable s ∧
      (∀ q, project (s q) = q) ∧ ∀ q ∈ groupU v, s q ∈ kerU v := by
  let R : Set (Kernel (LocalField v)) := (kerU v : Set _) ∪ (project ⁻¹' (groupU v : Set _))ᶜ
  have hp : Continuous (project (F:=LocalField v)) := QuotientGroup.continuous_mk
  have hm : MeasurableSet R := (kerU_open v).measurableSet.union
    ((groupU_open v).preimage hp).measurableSet.compl
  have hc (q : GroupFour (LocalField v)) : ∃ (p : Fin 4 × Fin 4) (x : Kernel (LocalField v)),
      project x = q ∧ entry x p.1 p.2 = 1 ∧ x ∈ R := by
    by_cases hq : q ∈ groupU v
    · obtain ⟨p,x,hx,he,hr⟩ := integral_normalized v q hq
      exact ⟨p,x,hx,he,Or.inl hr⟩
    · obtain ⟨p,x,hx,he⟩ := normalized_exists q
      exact ⟨p,x,hx,he,Or.inr (show project x ∉ groupU v by rw [hx]; exact hq)⟩
  obtain ⟨s,hs,he,hr⟩ := section_in hm hc
  exact ⟨s,hs,he,fun q hq => (hr q).resolve_right (fun h => h (show project (s q) ∈ groupU v
    by rw [he]; exact hq))⟩


end SelmerRank.QuadricWeilSection
