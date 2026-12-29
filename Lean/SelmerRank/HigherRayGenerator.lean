import SelmerRank.HigherRayFinite

/-! The set of admissible signed residues is the image of the ordinary units. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry CubicRayClass CubicIdealSeries CubicDivisor Filter
variable {K : Type} [Field K] [NumberField K]

variable (R : Finset (FinitePrime K)) (B : IntegralContent K)

def signedResidues : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool)) :=
  letI : Finite (𝓞 K ⧸ B.val) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (nonZeroDivisors.ne_zero B.property)
  letI := Fintype.ofFinite ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))
  Finset.univ.filter (fun p => ∃ u : (𝓞 K)ˣ,
    (Ideal.Quotient.mk B.val u.val,raySign (embed u.val)) = p)

theorem signed_residues_mem (a : 𝓞 K) :
    (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ signedResidues B ↔
      ∃ u : (𝓞 K)ˣ, Ideal.Quotient.mk B.val u.val = Ideal.Quotient.mk B.val a ∧
        raySign (embed u.val) = raySign (embed a) := by
  simp [signedResidues]

theorem signed_residues_stable (u : (𝓞 K)ˣ) (a : 𝓞 K)
    (ha : (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ signedResidues B) :
    (Ideal.Quotient.mk B.val (u.val*a),raySign (embed (u.val*a))) ∈ signedResidues B := by
  by_cases h₀ : a = 0
  · rwa [h₀,mul_zero,←h₀]
  obtain ⟨v,hv,h⟩ := (signed_residues_mem B _).mp ha
  refine (signed_residues_mem B _).mpr ⟨u*v,by rw [Units.val_mul,map_mul,map_mul,hv],?_⟩
  funext w
  have h₁ : (embed v.val).1 w < 0 ↔ (embed a).1 w < 0 := by simpa [raySign] using congrFun h w
  have hp : (embed v.val).1 w ≠ 0 := by
    change (mixedEmbedding K (algebraMap (𝓞 K) K v.val)).1 w ≠ 0
    rw [mixedEmbedding_apply_isReal]
    exact (map_ne_zero_iff _ (w.val.embedding_of_isReal w.property).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr v.ne_zero)
  unfold raySign
  apply decide_eq_decide.mpr
  change (mixedEmbedding K (algebraMap (𝓞 K) K (u.val*v.val))).1 w < 0 ↔
    (mixedEmbedding K (algebraMap (𝓞 K) K (u.val*a))).1 w < 0
  simp only [map_mul,Prod.fst_mul,Pi.mul_apply]
  change (embed u.val).1 w * (embed v.val).1 w < 0 ↔ (embed u.val).1 w * (embed a).1 w < 0
  rcases lt_trichotomy ((embed u.val).1 w) 0 with h₂|h₂|h₂
  · have h₃ : (embed a).1 w ≠ 0 := by
      change (mixedEmbedding K (algebraMap (𝓞 K) K a)).1 w ≠ 0
      rw [mixedEmbedding_apply_isReal]
      exact (map_ne_zero_iff _ (w.val.embedding_of_isReal w.property).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h₀)
    have h₄ : 0 < (embed v.val).1 w ↔ 0 < (embed a).1 w :=
      ⟨fun h => (lt_or_gt_of_ne h₃).resolve_left (mt h₁.mpr h.not_gt),
        fun h => (lt_or_gt_of_ne hp).resolve_left (mt h₁.mp h.not_gt)⟩
    rw [mul_neg_iff,mul_neg_iff]
    simp [h₂,h₂.not_gt,h₄]
  · simp [h₂]
  · rw [mul_neg_iff,mul_neg_iff]
    simp [h₂,h₂.not_gt,h₁]

theorem signed_generator (I : IntegralContent K) (hI : Away R I) :
    signedLabel R B I = 1 ↔ ∃ a, Ideal.span {a} = I.val ∧
      (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ signedResidues B := by
  rw [signed_label_eq R B I hI]
  apply (QuotientGroup.eq_one_iff _).trans
  rw [ray_principal_iff]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,h,(signed_residues_mem B _).mpr ⟨1,by rw [Units.val_one,map_one,ha.2.1],?_⟩⟩
    funext v
    have hp := ha.2.2 v
    have hp' : 0 < (embed (1:𝓞 K)).1 v := by
      change 0 < (mixedEmbedding K (algebraMap (𝓞 K) K 1)).1 v
      rw [map_one,map_one]
      exact zero_lt_one
    simp [raySign,hp.not_gt,hp'.not_gt]
  · rintro ⟨a,ha,h⟩
    obtain ⟨u,hu,hs⟩ := (signed_residues_mem B _).mp h
    let b := (u⁻¹).val * a
    refine ⟨b,⟨mul_ne_zero (Units.ne_zero _) (fun he => nonZeroDivisors.ne_zero I.property
      (by rw [← ha,he,Ideal.span_singleton_eq_bot.mpr rfl]; rfl)),?_,fun v => ?_⟩,?_⟩
    · unfold b
      rw [map_mul,←hu,←map_mul,Units.inv_mul,map_one]
    · have hn (x : 𝓞 K) (hx : x ≠ 0) : (embed x).1 v ≠ 0 := by
        change (mixedEmbedding K (algebraMap (𝓞 K) K x)).1 v ≠ 0
        rw [mixedEmbedding_apply_isReal]
        exact (map_ne_zero_iff _ (v.val.embedding_of_isReal v.property).injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx)
      have h₁ : (embed u.val).1 v < 0 ↔ (embed a).1 v < 0 := by simpa [raySign] using congrFun hs v
      have h₂ : (embed u.val).1 v * (embed b).1 v = (embed a).1 v := by
        change (mixedEmbedding K (algebraMap (𝓞 K) K u.val)).1 v *
          (mixedEmbedding K (algebraMap (𝓞 K) K b)).1 v = _
        rw [← Pi.mul_apply,←Prod.fst_mul,←map_mul,←map_mul]
        unfold b
        rw [←mul_assoc,Units.mul_inv,one_mul]
        rfl
      have h₃ : a ≠ 0 := fun he => nonZeroDivisors.ne_zero I.property
        (by rw [←ha,he,Ideal.span_singleton_eq_bot.mpr rfl]; rfl)
      rcases lt_or_gt_of_ne (hn u.val u.ne_zero) with h | h
      · exact pos_of_mul_neg_right (h₂.symm ▸ (h₁.mp h)) h.le
      · exact pos_of_mul_pos_right (h₂.symm ▸ (lt_or_gt_of_ne (hn a h₃)).resolve_left (mt h₁.mpr h.not_gt)) h.le
    · unfold b
      rw [←ha,Ideal.span_singleton_mul_left_unit (Units.isUnit _) _]

theorem signed_inverse_generator (hB : ∀ I : IntegralContent K, Away R I ↔ IsCoprime I.val B.val)
    (i : SignedRay R B) :
    ∃ J : IntegralContent K, IsCoprime J.val B.val ∧
      ∀ I, (Away R I ∧ signedLabel R B I = i) ↔ rayHasGenerator B (signedResidues B) J I := by
  obtain ⟨J,hJ,hj⟩ := signed_inverse R B hB i
  refine ⟨J,(hB J).mp hJ,fun I => ?_⟩
  have he (hI : Away R I) : signedLabel R B I = i ↔
      rayHasGenerator B (signedResidues B) J I := by
    have h : Away R (J*I) := fun v hv hd => (v.prime.dvd_or_dvd hd).elim (hJ v hv) (hI v hv)
    rw [←mul_eq_one_iff_inv_eq.mp hj,←mul_eq_one_iff_eq_inv',←signed_label_mul R B J I hJ hI]
    exact signed_generator R B (J*I) h
  refine ⟨fun h => (he h.1).mp h.2,fun h => ?_⟩
  have hI : Away R I := by
    obtain ⟨a,ha,hr⟩ := h
    obtain ⟨u,hu,_⟩ := (signed_residues_mem B a).mp hr
    apply (hB I).mpr
    rw [Ideal.isCoprime_iff_sup_eq]
    apply Ideal.eq_top_of_isUnit_mem _ _ u.isUnit
    rw [Submonoid.coe_mul] at ha
    have hm : a ∈ I.val := (Ideal.mul_le_right (I:=J.val) (J:=I.val))
      (ha ▸ Ideal.subset_span (by simp : a ∈ ({a}:Set (𝓞 K))))
    exact Submodule.mem_sup.mpr ⟨a,hm,u.val-a,Ideal.Quotient.eq.mp hu,by ring⟩
  exact ⟨hI,(he hI).mpr h⟩

theorem signed_asymptotic (hBW : BarroeroWidmerInput)
    (hB : ∀ I : IntegralContent K, Away R I ↔ IsCoprime I.val B.val)
    {G : Type} [CommGroup G] (g : SignedRay R B →* G) (hg : Function.Surjective g) :
    ∃ b a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R (g ∘ signedLabel R B) i X : ℝ) - b*X| ≤ C*X^a := by
  let : Finite (SignedRay R B) := signed_finite R B hB
  have hr := rayClassCount_asymptotic (H:=SignedRay R B) (G:=G) hBW R B (signedResidues B) (signed_residues_stable B) (signedLabel R B) g hg
    (signed_inverse_generator R B hB)
  exact hr

end SelmerRank.HigherRecord

