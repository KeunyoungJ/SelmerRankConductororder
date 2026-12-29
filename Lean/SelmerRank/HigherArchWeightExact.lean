import SelmerRank.HigherArchFamilyBound
import SelmerRank.HigherArchBranchUnique
import SelmerRank.HigherArchWindowExact
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory MulAction Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice QuarticPoint QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K]


theorem layer_weight_exact {X G S : Type} [Group G] [MulAction G X] [Fintype S] (d : S → ℕ)
    (s : S) (r f : X) (g : G) (W : Set G) (B : (Σ t, Fin (d t)) → Prop)
    (hd : 0 < d s) (hc : Nat.card (stabilizer G r) = d s)
    (hB : ∀ t j, B ⟨t,j⟩ ↔ t = s ∧ ((j.val+1:ℕ):ℕ∞) ≤ {w ∈ W | f = g • (w • r)}.encard) :
    weightOf r f g W = ∑ j, if B j then ENNReal.ofReal ((d j.1:ℝ)⁻¹) else 0 := by
  let : Finite (stabilizer G r) := Nat.finite_of_card_ne_zero (hc.trans_ne hd.ne')
  let E := {w ∈ W | f = g • (w • r)}
  let : Finite ↥E := by
    by_cases he : Nonempty ↥E
    · let w := he.some
      let φ : ↥E → stabilizer G r := fun x => ⟨w.val⁻¹*x.val,by
        rw [mem_stabilizer_iff,mul_smul,(MulAction.injective g) (x.property.2.symm.trans w.property.2),inv_smul_smul]⟩
      exact Finite.of_injective φ (fun _ _ h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
    · let : IsEmpty ↥E := not_nonempty_iff.mp he
      infer_instance
  have hE : E.Finite := Set.toFinite _
  have hN : E.ncard ≤ d s := by
    rw [←Nat.card_coe_set_eq,←hc]
    exact window_count r f g W
  rw [Fintype.sum_sigma,Finset.sum_eq_single s]
  · have hb (j : Fin (d s)) : B ⟨s,j⟩ ↔ j.val+1 ≤ E.ncard := by
      rw [hB,and_iff_right rfl]
      change (↑(j.val+1) ≤ E.encard) ↔ _
      rw [←hE.cast_ncard_eq,Nat.cast_le]
    simp_rw [hb]
    rw [weightOf,windowMultiplicity,hc]
    change (↑(d s):ℝ≥0∞)⁻¹ * ↑(Nat.card ↥E) = _
    rw [Nat.card_coe_set_eq E,←(min_eq_right hN : min (d s) E.ncard = E.ncard),←layer_sum E.ncard (d s),min_eq_right hN,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd),ENNReal.ofReal_natCast]
    by_cases h : j.val+1 ≤ E.ncard
    · rw [ite_eq_left h,ite_eq_left h,mul_one]
    · rw [ite_eq_right h,ite_eq_right h,mul_zero]
  · intro t _ ht
    simp [hB,ht]
  · simp

theorem layer_weight_four_exact (h : BranchFour K → QuadricWeilBeta.Arch K)
    (g : QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K))
    (D : Set (ArchPair K)) (s : BranchFour K) (p : ArchPair K) (hp : p ∈ signBase D s.1)
    (y : Fin 20 → K) (hy : ∃ u : QuadricWeilBeta.Arch K,
      embed y = u • sectionAt (sectionsFour s.1 s.2) p) :
    weightOf (h s • sectionAt (sectionsFour s.1 s.2) p) (embed y) g W =
      ∑ j : LayerFour K, if embedding y ∈ windowFour h g W D j then
        ENNReal.ofReal ((branchCount j.1.1:ℝ)⁻¹) else 0 := by
  apply layer_weight_exact (fun t : BranchFour K => branchCount t.1) s _ _ _ _
    (fun j => embedding y ∈ windowFour h g W D j) (branch_pos _) ((section_stabilizer _ _).trans
      (quadric_section_card_exact p s.1 hp.2 s.2))
  intro t j
  constructor
  · rintro ⟨q,hq,hw⟩
    obtain ⟨w,hw',_⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hw
    let i : Fin (j.val+1) := ⟨0,by omega⟩
    have he := (hw' i).2
    rw [←coords_embed] at he
    have he' := vectorCoords_injective he
    have hs := invariant_window_four t q hq.2 (g*w i*h t) y (by rw [mul_smul,mul_smul]; exact (hw' i).2)
    obtain ⟨u,hu⟩ := hy
    have hs' := invariant_window_four s p hp.2 u y (by rw [←coords_embed,hu])
    have hqp : q = p := mixedPair_embedding.injective (funext fun v => (hs v).symm.trans (hs' v))
    subst q
    have hσ : t.1 = s.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (tupleBase_disjoint hne) hq.2 hp.2
    obtain ⟨σ,a⟩ := t
    obtain ⟨σ',b⟩ := s
    dsimp only at hσ
    subst σ'
    have heq := he'.symm.trans hu
    have hb := section_four_distinct σ p hp.2 a b (u⁻¹ * (g*w i*h ⟨σ,a⟩)) (by
      rw [mul_smul,mul_smul,mul_smul,heq,inv_smul_smul])
    subst a
    refine ⟨rfl,?_⟩
    convert hw using 2
    ext w
    rw [←coords_embed]
    exact and_congr Iff.rfl vectorCoords_injective.eq_iff.symm
  · rintro ⟨rfl,hw⟩
    refine ⟨p,hp,?_⟩
    convert hw using 2
    ext w
    rw [←coords_embed]
    exact and_congr Iff.rfl vectorCoords_injective.eq_iff

theorem layer_weight_five_exact (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (h g : PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K)) (D : Set (ArchPair K))
    (p : ArchPair K) (hp : p ∈ D) (hr : archRegular p)
    (y : Fin 50 → K) (hy : ∃ u : PfaffianWeilBeta.Arch K, embed y = u • sectionAt (sectionsFive K) p) :
    weightOf (h • sectionAt (sectionsFive K) p) (embed y) g W =
      ∑ j : LayerFive K, if embedding y ∈ windowFive h g W D j then
        ENNReal.ofReal (((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹) else 0 := by
  have he := layer_weight_exact (fun _ : Unit => 5^Module.finrank ℚ K) ()
    (h • sectionAt (sectionsFive K) p) (embed y) g W
    (fun j => embedding y ∈ windowFive h g W D j.2) (by positivity)
    ((section_stabilizer _ _).trans (pfaffian_section_card_exact hInv hD N₀ hB p hr)) (by
      intro t j
      constructor
      · rintro ⟨q,hq,hw⟩
        obtain ⟨w,hw',_⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hw
        let i : Fin (j.val+1) := ⟨0,by omega⟩
        have hs := invariant_window_five hInv hD N₀ q (g*w i*h) y (by rw [mul_smul,mul_smul]; exact (hw' i).2)
        obtain ⟨u,hu⟩ := hy
        have hs' := invariant_window_five hInv hD N₀ p u y (by rw [←coords_embed,hu])
        have hqp : q = p := mixedPair_embedding.injective (funext fun v => (hs v).symm.trans (hs' v))
        subst q
        refine ⟨Subsingleton.elim _ _,?_⟩
        convert hw using 2
        ext w
        rw [←coords_embed]
        exact and_congr Iff.rfl vectorCoords_injective.eq_iff.symm
      · rintro ⟨_,hw⟩
        refine ⟨p,hp,?_⟩
        convert hw using 2
        ext w
        rw [←coords_embed]
        exact and_congr Iff.rfl vectorCoords_injective.eq_iff)
  rw [Fintype.sum_sigma,Fintype.sum_unique] at he
  exact he

end SelmerRank.HigherRecord
