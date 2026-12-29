import SelmerRank.QuarticSmoothChartRoots

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def smoothAdmissibleQuarticCosets (f : BinaryQuartic (LocalField v)) : Set (LocalQuarticCoset v) :=
  {q | ∃ g : Matrix (Fin 2) (Fin 2) (LocalField v), g.det≠0 ∧
      ∃ hg : (f.transform g).IsLocalIntegral v, localQuarticSmooth v (f.transform g) hg ∧
        Quotient.mk (localProjectiveRightSetoid v) g=q}

def quarticChartSource (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) (b : Bool) :
    BinaryQuartic (LocalIntegers v) :=
  (f.transform (quarticChartSwap v b)).integralLift v
    (f.transform_localGL2_integral v hf _ (quarticChartSwap_integral v b))

theorem quarticChartSource_shrunk (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (b : Bool) (a : LocalIntegers v) (k : ℕ) :
    quarticShrunk v (quarticChartSource v f hf b) a k=f.transform (quarticChartMatrix v b a k) := by
  have he : ((quarticChartSource v f hf b).map (LocalIntegers v).subtype)=f.transform (quarticChartSwap v b) := by rfl
  rw [quarticShrunk,show ((quarticChartSource v f hf b).translate a).map (LocalIntegers v).subtype =
      ((quarticChartSource v f hf b).map (LocalIntegers v).subtype).translate (a:LocalField v) by
        simp [BinaryQuartic.translate,BinaryQuartic.map_substitute,map_one,map_zero],he,
    BinaryQuartic.translate_eq_transform,BinaryQuartic.transform_mul_all,BinaryQuartic.transform_mul_all]
  congr 1
  unfold quarticChartMatrix
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem quarticChart_depth_zero_coset (b : Bool) (a : LocalIntegers v) :
    Quotient.mk (localProjectiveRightSetoid v) (quarticChartMatrix v b a 0) =
      Quotient.mk (localProjectiveRightSetoid v) 1 := by
  apply Quotient.sound
  apply localProjectiveRightRel_symm v
  refine ⟨1,one_ne_zero,quarticChartMatrix v b a 0,?_ ,by simp⟩
  unfold quarticChartMatrix
  apply localGL2_mul v (quarticChartSwap_integral v b)
  have he : localUniformizerPow v 0=1 := by simp [localUniformizerPow]
  rw [he]
  exact localGL2_upper v _ a.property

theorem localQuarticSmooth_congr {f f' : BinaryQuartic (LocalField v)}
    (hf : f.IsLocalIntegral v) (hf' : f'.IsLocalIntegral v) (he : f=f') :
    localQuarticSmooth v f hf ↔ localQuarticSmooth v f' hf' := by subst f'; rfl

/-- Every smooth admissible local coset is either the depth-zero
coset or one of the two verified affine chart arrivals. -/
theorem smoothAdmissible_has_chart (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant≠0) (q : smoothAdmissibleQuarticCosets v f) :
    ∃ b : Bool, ∃ a : LocalIntegers v, ∃ k : ℕ,
      Quotient.mk (localProjectiveRightSetoid v) (quarticChartMatrix v b a k)=q.val ∧
      (k=0 ∨ SmoothAffineChart v (quarticChartSource v f hf b) a k) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨g,hg,hfg,hs,hq⟩ := q.property
  obtain ⟨z,k,hz,_,u,w,hu,hw,hgw⟩ := quartic_cartan_denominator_bound v f hf hd g hg hfg
  obtain ⟨b,a,w',hw',he⟩ := localGL2_quartic_chart v u hu k
  let rep := quarticChartMatrix v b a k
  let W := w'*w
  have hW : localGL2 v W := localGL2_mul v hw' hw
  have hrep : g=z • (rep*W) := by rw [hgw,he,Matrix.mul_assoc]
  have hq' : Quotient.mk (localProjectiveRightSetoid v) rep=q.val := by
    rw [← hq]
    exact Quotient.sound ⟨z,hz,W,hW,hrep⟩
  refine ⟨b,a,k,hq',?_⟩
  by_cases hk : k=0
  · exact Or.inl hk
  · right
    have htransform : f.transform g=(f.transform rep).transform W := by
      rw [hrep,show z • (rep*W)=(z • 1)*(rep*W) by rw [Matrix.smul_mul,Matrix.one_mul],
        ← BinaryQuartic.transform_mul_all,BinaryQuartic.transform_scalar f z hz,← BinaryQuartic.transform_mul_all]
    have hfg' : ((f.transform rep).transform W).IsLocalIntegral v := htransform ▸ hfg
    have hs' : localQuarticSmooth v ((f.transform rep).transform W) hfg' :=
      (localQuarticSmooth_congr v hfg hfg' htransform).mp hs
    have hfr : (f.transform rep).IsLocalIntegral v :=
      (BinaryQuartic.transform_localGL2_integral_iff v (f.transform rep) W hW).mp hfg'
    have hsr : localQuarticSmooth v (f.transform rep) hfr :=
      (localQuarticSmooth_transform_iff v (f.transform rep) hfr W hW).mp hs'
    have hshrunk := quarticChartSource_shrunk v f hf b a k
    refine ⟨Nat.pos_of_ne_zero hk,hshrunk.symm ▸ hfr,?_⟩
    exact (localQuarticSmooth_congr v hfr _ hshrunk.symm).mp hsr

abbrev SmoothQuarticCosetCode (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) :=
  Option (Σ b : Bool, ↥(quarticSmoothChartRoots v (quarticChartSource v f hf b)))

/-- A uniform O(1) bound for the smooth-arrival portion of the actual
admissible binary quartic local cosets at every tame prime. -/
theorem smoothAdmissibleQuarticCosets_count (hv : (6:𝓞 K)∉v.asIdeal)
    (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) (hd : f.discInvariant≠0) :
    Finite (smoothAdmissibleQuarticCosets v f) ∧ Nat.card (smoothAdmissibleQuarticCosets v f)≤7 := by
  let h := fun q : smoothAdmissibleQuarticCosets v f => smoothAdmissible_has_chart v f hf hd q
  let b := fun q => (h q).choose
  let a := fun q => (h q).choose_spec.choose
  let k := fun q => (h q).choose_spec.choose_spec.choose
  have he (q : smoothAdmissibleQuarticCosets v f) :
      Quotient.mk (localProjectiveRightSetoid v) (quarticChartMatrix v (b q) (a q) (k q))=q.val ∧
      (k q=0 ∨ SmoothAffineChart v (quarticChartSource v f hf (b q)) (a q) (k q)) :=
    (h q).choose_spec.choose_spec.choose_spec
  let code (q : smoothAdmissibleQuarticCosets v f) : SmoothQuarticCosetCode v f hf :=
    if hk : k q=0 then none else some ⟨b q,⟨IsLocalRing.residue _ (a q),
      smoothAffineChart_mem_roots v hv _ _ _ ((he q).2.resolve_left hk)⟩⟩
  have hi : Function.Injective code := by
    intro q q' hh
    by_cases hq : k q=0
    · by_cases hq' : k q'=0
      · apply Subtype.ext
        rw [← (he q).1,← (he q').1,hq,hq',quarticChart_depth_zero_coset,quarticChart_depth_zero_coset]
      · unfold code at hh
        rw [dite_eq_left hq,dite_eq_right hq'] at hh
        cases hh
    · by_cases hq' : k q'=0
      · unfold code at hh
        rw [dite_eq_right hq,dite_eq_left hq'] at hh
        cases hh
      · unfold code at hh
        rw [dite_eq_right hq,dite_eq_right hq'] at hh
        have hh' := Option.some.inj hh
        have hB : b q=b q' := congrArg Sigma.fst hh'
        have hres : IsLocalRing.residue (LocalIntegers v) (a q)=IsLocalRing.residue (LocalIntegers v) (a q') :=
          congrArg (fun x : Σ b : Bool, ↥(quarticSmoothChartRoots v (quarticChartSource v f hf b)) =>
            x.2.val) hh'
        have hS := (he q').2.resolve_left hq'
        rw [← hB] at hS
        obtain ⟨hK,hclose⟩ := smoothAffineChart_unique v hv _ _ _ _ _ ((he q).2.resolve_left hq)
          hS (localResidue_eq_close v _ _ hres)
        apply Subtype.ext
        rw [← (he q).1,← (he q').1,← hB,← hK]
        exact Quotient.sound (quarticChart_same_coset v _ _ _ _ hclose)
  let : Finite (smoothAdmissibleQuarticCosets v f) := Finite.of_injective code hi
  refine ⟨inferInstance,(Nat.card_le_card_of_injective code hi).trans ?_⟩
  change Nat.card (Option (Σ b : Bool, ↥(quarticSmoothChartRoots v (quarticChartSource v f hf b))))≤7
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_sigma]
  have h₁ : ∑ b : Bool, Nat.card ↥(quarticSmoothChartRoots v (quarticChartSource v f hf b))≤∑ _ : Bool, 3 := by
    apply Finset.sum_le_sum
    intro b _
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      quarticSmoothChartRoots_card v (quarticChartSource v f hf b)
  have h₂ : (∑ b : Bool, Nat.card ↥(quarticSmoothChartRoots v (quarticChartSource v f hf b)))≤6 := by
    calc
      _ ≤ ∑ _ : Bool, 3 := h₁
      _ = 6 := by decide
  exact Nat.add_le_add_right h₂ 1

end SelmerRank
