import SelmerRank.WeilPairArrivals
import SelmerRank.AdelicAdmissibleProduct
import SelmerRank.QuarticLocalAdmissible

/-! Genuine local admissible cosets, their restricted product and the
reciprocal of the local cardinality. No local solubility assertion is
used in the cardinality identity. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option Elab.async false
noncomputable section
open NumberField Filter Set MulAction
open scoped Classical NumberField

namespace SelmerRank.WeilPairAdmissible
open WeilPairAction WeilPairCoset
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "O" => LocalIntegers v
variable {d m n k : ℕ} {N G : Type} [Group N] [Group G]

def arrival (C : Chart F N G m n k d) (U : Subgroup G) (a : Fin d → F)
    (P : (Fin d → F) → Prop) :
    letI := C.action
    AdmissibleCoset U a id P ≃ arrivals v C U a P := by
  letI := C.action
  let f : AdmissibleCoset U a id P → arrivals v C U a P :=
    Quotient.lift (fun x => ⟨coset U x.val,x.val,x.property,rfl⟩)
      (fun _ _ h => Subtype.ext (Quotient.sound h))
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        apply Quotient.sound
        change QuotientGroup.rightRel U x.val y.val
        exact Quotient.exact (show coset U x.val = coset U y.val from congrArg Subtype.val h)
  · rintro ⟨_,g,hg,rfl⟩
    exact ⟨admissibleCosetMk U a id P g hg,rfl⟩

section Local
variable [MulAction G (Fin d → LocalField v)] (U : Subgroup G)
  (a : Fin d → LocalField v) (Δ : K) (hΔ : Δ ≠ 0)
  (D : (Fin d → LocalField v) → LocalField v)
  (hD : ∀ g : G, D (g • a) = algebraMap K (LocalField v) Δ)
  (δ : (Fin d → LocalIntegers v) → LocalIntegers v)
  (he : ∀ b, (δ b : LocalField v) = D ((LocalIntegers v).subtype ∘ b))
  (hb : ∀ b, δ b ≠ 0 →
    Finite (AdmissibleCoset U ((LocalIntegers v).subtype ∘ b) id (localVectorIntegral v)) ∧
    (localNatOrder v (δ b) = 0 →
      Nat.card (AdmissibleCoset U ((LocalIntegers v).subtype ∘ b) id (localVectorIntegral v)) = 1))

include hΔ hD he hb in
theorem local_counts :
    Finite (AdmissibleCoset U a id (localVectorIntegral v)) ∧
    (localVectorIntegral v a → coeffOrder v Δ = 0 →
      Nat.card (AdmissibleCoset U a id (localVectorIntegral v)) = 1) := by
  have h (g : G) (hg : localVectorIntegral v (g • a)) :
      Finite (AdmissibleCoset U a id (localVectorIntegral v)) ∧
      (coeffOrder v Δ = 0 → Nat.card (AdmissibleCoset U a id (localVectorIntegral v)) = 1) := by
    let b : Fin d → O := fun i => ⟨(g • a) i,hg i⟩
    have he' : (δ b : F) = algebraMap K F Δ := (he b).trans (hD g)
    have hn : δ b ≠ 0 := by
      intro hz
      rw [hz,ZeroMemClass.coe_zero] at he'
      exact hΔ ((algebraMap K F).injective (he'.symm.trans (map_zero _).symm))
    let e := AdmissibleCoset.translateEquiv U g a (localVectorIntegral v)
    let hf : Finite (AdmissibleCoset U (g • a) id (localVectorIntegral v)) := (hb b hn).1
    refine ⟨Finite.of_equiv _ e,fun hν => (Nat.card_congr e).symm.trans ((hb b hn).2 ?_)⟩
    apply residueThreshold_injective
    rw [←localNatOrder_val v _ hn,he',localValuation_algebraMap_exp v hΔ,hν,neg_zero]
    rfl
  constructor
  · by_cases hn : Nonempty (AdmissibleCoset U a id (localVectorIntegral v))
    · obtain ⟨x⟩ := hn
      exact (h x.out.val x.out.property).1
    · let : IsEmpty (AdmissibleCoset U a id (localVectorIntegral v)) := not_nonempty_iff.mp hn
      infer_instance
  · exact fun ha => (h 1 (by rwa [one_smul])).2

end Local

abbrev Models (K : Type) [Field K] [NumberField K] (d : ℕ) :=
  ∀ v : FinitePrime K, Fin d → LocalField v

def model (a : Fin d → K) : Models K d := fun v => algebraMap K (LocalField v) ∘ a

def integral (a : Models K d) : Prop := ∀ v, localVectorIntegral v (a v)

theorem model_eventually (a : Fin d → K) :
    ∀ᶠ v : FinitePrime K in cofinite, localVectorIntegral v (model a v) := by
  have h : ∀ᶠ v : FinitePrime K in cofinite, ∀ i, coeffOrder v (a i) = 0 :=
    eventually_all.mpr fun i => coeffOrder_cofinite _
  filter_upwards [h] with v hv
  exact fun i => localValuation_algebraMap_le_one v _ (by rw [hv])

section Adeles
variable {L : FinitePrime K → Type} [∀ v, Group (L v)]
  [∀ v, MulAction (L v) (Fin d → LocalField v)] (U : ∀ v, Subgroup (L v))
  (a : Fin d → K) (Δ : K)
  (h : ∀ v : FinitePrime K,
    Finite (AdmissibleCoset (U v) (model a v) id (localVectorIntegral v)) ∧
    (localVectorIntegral v (model a v) → coeffOrder v Δ = 0 →
      Nat.card (AdmissibleCoset (U v) (model a v) id (localVectorIntegral v)) = 1))

include h in
theorem global_counts :
    let P := fun v : FinitePrime K => localVectorIntegral v (d:=d)
    Finite (RestrictedProductAdmissible U (model a) P) ∧
    Nat.card (RestrictedProductAdmissible U (model a) P) =
      ∏ᶠ v : FinitePrime K, Nat.card (LocalProductAdmissible U (model a) P v) ∧
    (Nonempty (RestrictedProductAdmissible U (model a) P) ↔
      ∀ v : FinitePrime K, ∃ g : L v, localVectorIntegral v (g • model a v)) := by
  let P := fun v : FinitePrime K => localVectorIntegral v (d:=d)
  have hgood : ∀ᶠ v in cofinite, P v (model a v) ∧ Nat.card (LocalProductAdmissible U (model a) P v) = 1 := by
    filter_upwards [model_eventually a,coeffOrder_cofinite Δ] with v hv hν
    exact ⟨hv,(h v).2 hv hν⟩
  have hs := eventually_cofinite.mp hgood
  let S := hs.toFinset
  have hg : ∀ v ∉ S, P v (model a v) ∧ Nat.card (LocalProductAdmissible U (model a) P v) = 1 :=
    fun v hv => not_not.mp (fun hn => hv (hs.mem_toFinset.mpr hn))
  obtain ⟨hf,hc⟩ := restrictedProductAdmissible_card U (model a) P S hg (fun v => (h v).1)
  refine ⟨hf,hc,?_,?_⟩
  · rintro ⟨x⟩ v
    exact ⟨x.out.val v,x.out.property v⟩
  · intro ha
    choose g hg' using ha
    exact ⟨(restrictedProductAdmissibleEquiv U (model a) P S hg).symm
      (fun v => admissibleCosetMk (U v.val) (model a v.val) id (P v.val) (g v.val) (hg' v.val))⟩

end Adeles
end SelmerRank.WeilPairAdmissible
