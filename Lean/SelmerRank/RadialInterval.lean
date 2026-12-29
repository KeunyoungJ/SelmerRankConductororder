import SelmerRank.RecordEvents

set_option autoImplicit false
noncomputable section
open NumberField Set
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem radialRecordEvent_interval (H : HilbertInput K) (Γ : FiniteTwistGroup K)
    (b : RamifiedTestRecord H Γ) (j : ℕ) (f : Γ.val → Bool) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ u ≤ 1 ∧ radialRecordEvent H Γ b j f = Ico l u := by
  let := Γ.property
  let := Fintype.ofFinite Γ.val
  have h (T : Finset Γ.val) : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ u ≤ 1 ∧
      {t | t ∈ radialRecord j ∧ ∀ d ∈ T, decide (t*recordCost H Γ b d < 1) = f d} = Ico l u := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1/((j:ℝ)+2),1/((j:ℝ)+1),by positivity,by positivity,?_,?_⟩
      · exact (div_le_one (by positivity)).mpr (by linarith)
      · ext t
        simp [radialRecord]
    | @insert d T hd ih =>
      obtain ⟨l,u,hl,hu,hu',he⟩ := ih
      let c := recordCost H Γ b d
      have hc := recordCost_pos H Γ b d
      cases hf : f d
      · refine ⟨max l c⁻¹,u,hl.trans_le (le_max_left _ _),hu,hu',?_⟩
        ext t
        have hh : t ∈ {t | t ∈ radialRecord j ∧ ∀ d' ∈ T, decide (t*recordCost H Γ b d' < 1) = f d'} ↔
            t ∈ Ico l u := by rw [he]
        simp only [mem_ofPred_eq,Finset.mem_insert,forall_eq_or_imp,mem_Ico,max_le_iff]
        rw [hf,decide_eq_false_iff_not,not_lt,← div_le_iff₀ hc,one_div]
        change (t ∈ radialRecord j ∧ (c⁻¹ ≤ t ∧ ∀ d' ∈ T, decide (t*recordCost H Γ b d' < 1) = f d')) ↔
          (l ≤ t ∧ c⁻¹ ≤ t) ∧ t < u
        have hh' : (t ∈ radialRecord j ∧ ∀ d' ∈ T, decide (t*recordCost H Γ b d' < 1) = f d') ↔ l ≤ t ∧ t < u := hh
        tauto
      · refine ⟨l,min u c⁻¹,hl,lt_min hu (inv_pos.mpr hc),(min_le_left _ _).trans hu',?_⟩
        ext t
        have hh : t ∈ {t | t ∈ radialRecord j ∧ ∀ d' ∈ T, decide (t*recordCost H Γ b d' < 1) = f d'} ↔
            t ∈ Ico l u := by rw [he]
        simp only [mem_ofPred_eq,Finset.mem_insert,forall_eq_or_imp,mem_Ico,lt_min_iff]
        rw [hf,decide_eq_true_eq,← lt_div_iff₀ hc,one_div]
        have hh' : (t ∈ radialRecord j ∧ ∀ d' ∈ T, decide (t*recordCost H Γ b d' < 1) = f d') ↔ l ≤ t ∧ t < u := hh
        tauto
  obtain ⟨l,u,hl,hu,hu',he⟩ := h Finset.univ
  refine ⟨l,u,hl,hu,hu',?_⟩
  simpa [radialRecordEvent] using he

end SelmerRank
