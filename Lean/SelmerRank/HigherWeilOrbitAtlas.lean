import SelmerRank.HigherWeilGluing

/-! The true local orbit quotient and the finite stabilizer weights.
Measurability of the stabilizer on a section follows from the measurable
fiber multiplicity of the map from group times section. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4600
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology Matrix
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilOrbitAtlas
open HigherWeilGluing HigherWeilIntegralWeight HigherWeilMultiplicity
open HigherWeilPatchVolume HigherWeilOrbitVolume HigherWeilFiberVolume
open WeilPairAction WeilPairCoset HigherSiegel

variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    (v : FinitePrime K)
local notation "F" => LocalField v
local notation "X" => Fin d → F
local notation "Z" => Fin 2 → F

variable (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)

def classes :=
  letI := C.action
  MulAction.orbitRel.Quotient G (X)

def label (x : X) : classes v C :=
  letI := C.action
  Quotient.mk _ x

theorem label_eq (x y : X) :
    label v C x = label v C y ↔ ∃ g, C.act g y = x := by
  let := C.action
  exact Quotient.eq

def orbitWeight (q : classes v C) : ℝ≥0∞ :=
  (stab v C (Quotient.out q) : ℝ≥0∞)⁻¹

theorem weight_label (x : X) :
    orbitWeight v C (label v C x) = (stab v C x : ℝ≥0∞)⁻¹ := by
  let := C.action
  obtain ⟨g,hg⟩ := (label_eq v C (Quotient.out (label v C x)) x).mp (Quotient.out_eq _)
  have he : stab v C x = stab v C (Quotient.out (label v C x)) :=
    Nat.card_congr (MulAction.stabilizerEquivStabilizer (g:=g) (a:=x) hg.symm).toEquiv
  unfold orbitWeight
  rw [he]

def weighted : Measure (X) :=
  ((localFieldVectorHaar v d).restrict {x | localVectorIntegral v x}).withDensity
    (fun y => (M v C U y)⁻¹)

def family (σ : (Z) → (X)) (T : Set (Z)) :=
  (HigherWeilPatchVolume.orbit C.act σ) '' (univ ×ˢ T)

theorem family_mem (p : (X) → (Z)) (hinv : ∀ g x, p (C.act g x) = p x)
    (σ : (Z) → (X)) (T : Set (Z)) (hσ : ∀ z ∈ T, p (σ z) = z) (x : X) :
    x ∈ family v C σ T ↔ p x ∈ T ∧ label v C x = label v C (σ (p x)) := by
  rw [label_eq]
  constructor
  · rintro ⟨⟨g,z⟩,hz,rfl⟩
    change p (C.act g⁻¹ (σ z)) ∈ T ∧ ∃ h, C.act h (σ (p (C.act g⁻¹ (σ z)))) = C.act g⁻¹ (σ z)
    rw [hinv,hσ z hz.2]
    exact ⟨hz.2,g⁻¹,rfl⟩
  · rintro ⟨hx,g,hg⟩
    refine ⟨(g⁻¹,p x),⟨trivial,hx⟩,?_⟩
    change C.act g⁻¹⁻¹ (σ (p x)) = x
    rwa [inv_inv]

theorem family_cut (p : (X) → (Z)) (hinv : ∀ g x, p (C.act g x) = p x)
    (σ : (Z) → (X)) (T : Set (Z)) (hσ : ∀ z ∈ T, p (σ z) = z)
    (D : Set (Z)) (hs : D ⊆ T) :
    family v C σ T ∩ p ⁻¹' D = family v C σ D := by
  ext x
  rw [mem_inter_iff,mem_preimage,family_mem v C p hinv σ T hσ,
    family_mem v C p hinv σ D (fun z hz => hσ z (hs hz))]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩

variable [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G} {c : LocalField v}

theorem family_open (σ : (Z) → (X)) (T : Set (Z)) (hT : IsOpen T)
    (h : ∀ z ∈ T, ∀ g, Around v μ (HigherWeilPatchVolume.orbit C.act σ) c g z) :
    IsOpen (family v C σ T) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨⟨g,z⟩,hz,rfl⟩
  obtain ⟨B,D,hB,_,hg,hD,_,hd,H⟩ := h z hz.2 g
  exact ⟨_,image_mono (Set.prod_mono (subset_univ B) (inter_subset_right (s:=D) (t:=T))),
    H.opened _ (Set.prod_mono Subset.rfl inter_subset_left) (hB.prod (hD.inter hT)),
    ⟨(g,z),⟨hg,hd,hz.2⟩,rfl⟩⟩

variable [BorelSpace G] [SecondCountableTopology G] [IsTopologicalGroup G]

theorem weight_measurable (hu : IsCompact (U : Set G))
    (σ : (Z) → (X)) (T : Set (Z)) (hT : MeasurableSet T) (hc : ContinuousOn σ T)
    (hs : Separate (HigherWeilPatchVolume.orbit C.act σ) T)
    (h : ∀ z ∈ T, ∀ g, Around v μ (HigherWeilPatchVolume.orbit C.act σ) c g z)
    (hf : ∀ z ∈ T, Finite (arrivals v C U (σ z) (localVectorIntegral v)))
    (hp : ∀ z ∈ T, ∃ g, localVectorIntegral v (C.act g (σ z))) :
    Measurable (T.indicator (fun z => orbitWeight v C (label v C (σ z)))) := by
  let := C.action
  let f := HigherWeilPatchVolume.orbit C.act σ
  let q := count f (univ ×ˢ T)
  have hq : Measurable q :=
    (HigherWeilFiberVolume.area (MeasurableSet.univ.prod hT) (fun x hx => h x.2 hx.2 x.1)).1
  let s := T.piecewise σ (fun _ => 0)
  have hm : Measurable s := hc.measurable_piecewise continuousOn_const hT
  have he : T.indicator (fun z => orbitWeight v C (label v C (σ z))) =
      T.indicator (fun z => (q (s z))⁻¹) := by
    funext z
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz,indicator_of_mem hz,weight_label,show s z = σ z from
        Set.piecewise_eq_of_mem _ _ _ hz]
      have := HigherWeilFiniteStabilizer.finite v C U hu σ z _ (hf z hz) (hp z hz) (h z hz)
      have hd : domain f T (fun _ => True) = univ ×ˢ T := by ext x; simp [domain]
      have e := count_stabilizer σ f (fun _ => rfl) T (fun _ => True) hs (1,z) ⟨hz,trivial⟩
      have e' : f (1,z) = σ z := by
        change C.act (1:G)⁻¹ (σ z) = _
        rw [inv_one,Chart.act_one]
      rw [hd,e',ENat.card_eq_coe_natCard,ENat.toENNReal_coe] at e
      exact (congrArg Inv.inv e).symm
    · simp [hz]
  rw [he]
  exact ((hq.comp hm).inv).indicator hT

theorem pushforward (hu : IsCompact (U : Set G)) [SFinite μ]
    (b : ℝ≥0∞) (hb : b ≠ 0) (hb' : b ≠ ⊤)
    (hm : Continuous (matrix C)) (ha : ∀ g x, matrix C g *ᵥ x = C.act g x)
    (hmass : ∀ x, μ {g | localVectorIntegral v (C.act g⁻¹ x)} = M v C U x * b)
    (p : (X) → (Z)) (hp : Measurable p) (hinv : ∀ g x, p (C.act g x) = p x)
    (S : Set (X)) (hS : ∀ g x, x ∈ S → C.act g x ∈ S)
    (hf : ∀ x ∈ S, Finite (arrivals v C U x (localVectorIntegral v)))
    (hi : ∀ x ∈ S, ∃ g, localVectorIntegral v (C.act g x))
    (hs : ∀ x ∈ S, ∃ σ : (Z) → (X), σ (p x) = x ∧
      ∀ᶠ z in 𝓝 (p x), p (σ z) = z ∧ σ z ∈ S ∧ ContinuousAt σ z ∧
        ∀ g, Around v μ (HigherWeilPatchVolume.orbit C.act σ) c g z) :
    IsOpen S ∧ Measurable (weight p (label v C) (orbitWeight v C) S) ∧
      ((weighted v C U).restrict S).map p =
        (ENNReal.ofReal ‖c‖ * b) • (localFieldVectorHaar v 2).withDensity
          (weight p (label v C) (orbitWeight v C) S) := by
  apply disintegrate hp
  intro x hx
  obtain ⟨σ,hxσ,hσ⟩ := hs x hx
  obtain ⟨T,ht,hT,hxT⟩ := mem_nhds_iff.mp hσ
  have hr (z) (hz : z ∈ T) : p (σ z) = z := (ht hz).1
  have hy (z) (hz : z ∈ T) : σ z ∈ S := (ht hz).2.1
  have hc : ContinuousOn σ T := fun _ hz => (ht hz).2.2.1.continuousWithinAt
  have hA (z) (hz : z ∈ T) (g) : Around v μ (HigherWeilPatchVolume.orbit C.act σ) c g z :=
    (ht hz).2.2.2 g
  have hsep : Separate (HigherWeilPatchVolume.orbit C.act σ) T := by
    apply separate_of_recover p
    intro a h
    change p (C.act a.1⁻¹ (σ a.2)) = _
    rw [hinv,hr _ h]
  have ho := family_open v C σ T hT hA
  have hmem := family_mem v C p hinv σ T hr
  refine ⟨⟨family v C σ T,T,σ,ho,hT.measurableSet,hc,hr,hmem,
    weight_measurable v C U hu σ T hT.measurableSet hc hsep hA
      (fun z hz => hf _ (hy z hz)) (fun z hz => hi _ (hy z hz)),?_⟩,?_,?_⟩
  · intro D hD hd
    have hE := (HigherWeilIntegralWeight.integral v C U hu μ b hb hb' hm ha hmass σ D hd
      (fun a b ha hb => hsep a b (hD ha) (hD hb)) c (fun z hz => hA z (hD hz))
      (fun z hz => hf _ (hy z (hD hz))) (fun z hz => hi _ (hy z (hD hz)))).2.2
    have he := ho.measurableSet.inter (hd.preimage hp)
    rw [weighted,withDensity_apply _ he,Measure.restrict_restrict he,
      family_cut v C p hinv σ T hr D hD,mul_assoc]
    simp only [weight_label]
    exact hE
  · exact (hmem x).mpr ⟨hxT,by rw [hxσ]⟩
  · rintro _ ⟨⟨g,z⟩,hz,rfl⟩
    exact hS g⁻¹ _ (hy z hz.2)

end SelmerRank.HigherWeilOrbitAtlas
