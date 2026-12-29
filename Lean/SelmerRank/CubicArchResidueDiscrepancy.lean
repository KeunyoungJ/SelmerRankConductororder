import SelmerRank.CubicNormalizedCovolume
import SelmerRank.ArchCoordinates
import SelmerRank.QuarticArchResidueDiscrepancy

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Set
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev CubicArchCoordIndex (K : Type) [Field K] [NumberField K] := Σ _ : Fin 10, index K

def cubicArchStdBasis (K : Type) [Field K] [NumberField K] :
    Basis (CubicArchCoordIndex K) ℝ (Fin 10 → mixedSpace K) := Pi.basis (fun _ => stdBasis K)

def cubicArchCoordinates (K : Type) [Field K] [NumberField K] :
    (Fin 10 → mixedSpace K) ≃L[ℝ] (CubicArchCoordIndex K → ℝ) := (cubicArchStdBasis K).equivFunL

theorem cubicArchCoordIndex_card :
    Fintype.card (CubicArchCoordIndex K) = 10 * Module.finrank ℚ K := by
  simp only [CubicArchCoordIndex,Fintype.card_sigma,archCoordinates_index_card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

instance cubicArchCoordIndex_nonempty : Nonempty (CubicArchCoordIndex K) :=
  Fintype.card_pos_iff.mp (by rw [cubicArchCoordIndex_card]; exact Nat.mul_pos (by decide) Module.finrank_pos)

theorem cubicArchStdBasis_volume : volume (ZSpan.fundamentalDomain (cubicArchStdBasis K)) = 1 := by
  have he : ZSpan.fundamentalDomain (cubicArchStdBasis K) =
      Set.pi univ (fun _ : Fin 10 => ZSpan.fundamentalDomain (stdBasis K)) := by
    ext x
    rw [ZSpan.mem_fundamentalDomain,Set.mem_pi]
    simp only [cubicArchStdBasis,Sigma.forall,Pi.basis_repr,Set.mem_univ,true_implies,ZSpan.mem_fundamentalDomain]
  rw [he,volume_pi_pi]
  simp [volume_fundamentalDomain_stdBasis]

theorem cubicArchCoordinates_measurePreserving :
    MeasurePreserving (cubicArchCoordinates K) volume volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 10→mixedSpace K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin 10→mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 10=>(volume : Measure (mixedSpace K)))
  refine ⟨(cubicArchCoordinates K).continuous.measurable,?_⟩
  have he : (cubicArchStdBasis K).addHaar = (volume : Measure (Fin 10 → mixedSpace K)) := by
    rw [Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
      ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (cubicArchStdBasis K) volume),cubicArchStdBasis_volume]
  rw [← he,Basis.map_addHaar]
  have hb : (cubicArchStdBasis K).map (cubicArchCoordinates K).toLinearEquiv =
      Pi.basisFun ℝ (CubicArchCoordIndex K) := by
    ext i j
    simp [cubicArchCoordinates,Basis.equivFunL,Pi.single_apply,eq_comm]
  rw [hb,Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
    ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (Pi.basisFun ℝ (CubicArchCoordIndex K)) volume),
    ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

theorem cubicArchCoordinates_bound (p : Fin 10 → mixedSpace K) (i : CubicArchCoordIndex K) :
    |cubicArchCoordinates K p i| ≤ ‖p i.1‖ := by
  obtain ⟨i,j⟩ := i
  change |(Pi.basis (fun _ : Fin 10 => stdBasis K)).repr p ⟨i,j⟩| ≤ _
  rw [Pi.basis_repr]
  exact archCoordinates_left_bound (p i,p i) j

def cubicCoordinateLattice (q : CubicAdelicClass K) :
    Submodule ℤ (CubicArchCoordIndex K → ℝ) :=
  ZLattice.comap ℝ (cubicCoefficientLattice q) (cubicArchCoordinates K).symm.toLinearMap

instance cubicCoordinateLattice_discrete (q : CubicAdelicClass K) :
    DiscreteTopology (cubicCoordinateLattice q) :=
  inferInstanceAs (DiscreteTopology
    (ZLattice.comap ℝ (cubicCoefficientLattice q) (cubicArchCoordinates K).symm.toLinearMap))

instance cubicCoordinateLattice_isZLattice (q : CubicAdelicClass K) :
    IsZLattice ℝ (cubicCoordinateLattice q) :=
  inferInstanceAs (IsZLattice ℝ
    (ZLattice.comap ℝ (cubicCoefficientLattice q) (cubicArchCoordinates K).symm.toLinearMap))

theorem cubicCoordinateLattice_covolume (q : CubicAdelicClass K) :
    ZLattice.covolume (cubicCoordinateLattice q) =
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^10 := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 10→mixedSpace K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin 10→mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 10=>(volume : Measure (mixedSpace K)))
  have hmp : MeasurePreserving ((cubicArchCoordinates K).toHomeomorph.toMeasurableEquiv) :=
    cubicArchCoordinates_measurePreserving
  rw [cubicCoordinateLattice,ZLattice.covolume_comap _ _ _ hmp.symm,cubicCoefficientLattice_covolume]

theorem cubicCoordinateLattice_mem (q : CubicAdelicClass K) (x : CubicArchCoordIndex K → ℝ) :
    x ∈ cubicCoordinateLattice q ↔ ∃ f : TernaryCubic K,
      cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f) ∧
        cubicArchCoordinates K (fun i => mixedEmbedding K (f.coordinates i)) = x := by
  change (cubicArchCoordinates K).symm x ∈ cubicCoefficientLattice q ↔ _
  rw [cubicCoefficientLattice_mem]
  simp only [ContinuousLinearEquiv.eq_symm_apply]

theorem cubicCoordinateLattice_separation (q : CubicAdelicClass K) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ x ∈ cubicCoordinateLattice q,
      x ≠ 0 → d ≤ euclideanCoordinateNorm x := by
  let L := cubicCoordinateLattice q
  have ho : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_singleton_iff.mp ho
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,?_⟩
  intro x hx hx0
  let y : L := ⟨x,hx⟩
  have hn : ε ≤ ‖x‖ := by
    by_contra! hn
    apply hx0
    exact congrArg Subtype.val (h y (by simpa [dist_zero_right] using hn))
  exact (min_le_left ε 1).trans (hn.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).mpr
    (fun i => by simpa only [Real.norm_eq_abs,euclideanCoordinateNorm] using euclideanCoordinateNorm_ge x i)))

end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicLatticeSaving (K : Type) [Field K] [NumberField K] : ℝ :=
  1/(24*(Module.finrank ℚ K:ℝ))

def cubicBoxExponent (K : Type) [Field K] [NumberField K] (ρ : ℝ) : ℝ :=
  (1/12+ρ)/(Module.finrank ℚ K:ℝ)

theorem cubicLatticeSaving_pos : 0 < cubicLatticeSaving K := by
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unfold cubicLatticeSaving
  positivity

/-- A slightly smaller torus cutoff lets us count in the original coordinates.
Every proper coordinate projection of the enlarged isotropic box has the
required saving, uniformly in the congruence sublattice and the translate. -/
theorem cubicBoxExponent_proper {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : 10*ρ ≤ cubicLatticeSaving K) {k : ℕ}
    (hk : k < Fintype.card (CubicArchCoordIndex K)) :
    cubicBoxExponent K ρ * (k:ℝ) ≤ 5/6-cubicLatticeSaving K := by
  rw [cubicArchCoordIndex_card] at hk
  have hk' : (k:ℝ)+1 ≤ 10*(Module.finrank ℚ K:ℝ) := by exact_mod_cast hk
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unfold cubicLatticeSaving at hsmall ⊢
  unfold cubicBoxExponent
  field_simp at hsmall ⊢
  nlinarith [mul_le_mul_of_nonneg_left hk' hρ]

theorem cubicBox_widths {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = Fintype.card (CubicArchCoordIndex K)) (R Z d ρ : ℝ) (hR : 1 ≤ R) (hZ : 1 ≤ Z)
    (hd : 0 < d) (hd' : d ≤ 1) (hρ : 0 ≤ ρ) (hsmall : 10*ρ ≤ cubicLatticeSaving K) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ),
      (∏ _i ∈ S, 2*(R*Z^(cubicBoxExponent K ρ)))/d^S.card) ≤
      (2:ℝ)^(Fintype.card ι)*
        ((2*R/d)^(Fintype.card ι)*Z^(5/6-cubicLatticeSaving K)) := by
  let B := (2*R/d)^(Fintype.card ι)*Z^(5/6-cubicLatticeSaving K)
  let S := (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ)
  change ∑ T ∈ S, _ ≤ _
  calc
    _ ≤ ∑ _T ∈ S, B := by
      apply Finset.sum_le_sum
      intro T hT
      have hc : T.card < Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _,(Finset.mem_filter.mp hT).2⟩)
      rw [Finset.prod_const,←div_pow,show 2*(R*Z^(cubicBoxExponent K ρ))/d=
        2*R/d*Z^(cubicBoxExponent K ρ) by ring,mul_pow,←Real.rpow_mul_natCast (by linarith : 0 ≤ Z)]
      refine mul_le_mul (pow_le_pow_right₀ ?_ hc.le)
        (Real.rpow_le_rpow_of_exponent_le hZ (cubicBoxExponent_proper hρ hsmall (hc.trans_eq hι)))
        (Real.rpow_nonneg (by linarith) _) (by positivity)
      exact (le_div_iff₀ hd).mpr (by linarith)
    _ = (S.card:ℝ)*B := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
      have h := Finset.card_le_card (Finset.filter_subset (fun S : Finset ι => S ≠ Finset.univ)
        (Finset.univ : Finset ι).powerset)
      rw [Finset.card_powerset,Finset.card_univ] at h
      exact_mod_cast h

theorem cubicProjectedLatticeError (q : CubicAdelicClass K) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Submodule ℤ (CubicArchCoordIndex K → ℝ))
      [DiscreteTopology L] [IsZLattice ℝ L], L ≤ cubicCoordinateLattice q →
      ∀ (U : Set (CubicArchCoordIndex K → ℝ)) (u : CubicArchCoordIndex K → ℝ)
        (Z ρ : ℝ), 1 ≤ Z → 0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
        (∀ x ∈ U, ∀ i, |x i + u i| ≤ R * Z^(cubicBoxExponent K ρ)) →
          projectedLatticeError L U ≤ C*Z^(5/6-cubicLatticeSaving K) := by
  obtain ⟨d,hd,hd',hsep⟩ := cubicCoordinateLattice_separation q
  refine ⟨(2:ℝ)^(Fintype.card (CubicArchCoordIndex K))*
    (2*R/d)^(Fintype.card (CubicArchCoordIndex K)),by positivity,?_⟩
  intro L _ _ hL U u Z ρ hZ hρ hsmall hbox
  let r := R * Z^(cubicBoxExponent K ρ)
  let l := fun i => -u i-r
  let b := fun i => -u i+r
  have hu : ∀ i, l i ≤ b i := by
    have hr : 0 ≤ r := by unfold r; positivity
    intro i
    dsimp [l,b]
    linarith
  have hx (x) (hx : x ∈ U) (i) : l i ≤ x i ∧ x i ≤ b i := by
    have hi : |x i + u i| ≤ r := hbox x hx i
    rw [abs_le] at hi
    dsimp [l,b]
    constructor <;> linarith
  apply (projectedLatticeError_le_box L U l b hx hu hd (fun x hx => hsep x (hL (show x ∈ L from hx)))).trans
  have he (i) : b i-l i = 2*(R * Z^(cubicBoxExponent K ρ)) := by dsimp [l,b,r]; ring
  simp only [he]
  rw [mul_assoc ((2:ℝ)^(Fintype.card (CubicArchCoordIndex K)))]
  exact cubicBox_widths (K:=K) (ι:=CubicArchCoordIndex K) rfl R Z d ρ hR hZ hd hd' hρ hsmall

end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cubicProjectedDiscrepancy (hBW : BarroeroWidmerProjectionInput)
    (q : CubicAdelicClass K) (R : ℝ) (hR : 1 ≤ R)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (CubicArchCoordIndex K → ℝ)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Submodule ℤ (CubicArchCoordIndex K → ℝ))
      [DiscreteTopology L] [IsZLattice ℝ L], L ≤ cubicCoordinateLattice q →
      ∀ (p : P) (u : CubicArchCoordIndex K → ℝ) (Z ρ : ℝ), 1 ≤ Z →
      0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
      (∀ x, (∃ w, F ((p,x),w)) → ∀ i, |x i| ≤ R * Z^(cubicBoxExponent K ρ)) →
      latticeDiscrepancy L {x | ∃ w, F ((p,x+u),w)} ≤ C * Z^(5/6-cubicLatticeSaving K) := by
  obtain ⟨B,hB,hb⟩ := hBW.translated F hF
  obtain ⟨A,hA,ha⟩ := cubicProjectedLatticeError q R hR
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  intro L _ _ hL p u Z ρ hZ hρ hsmall hbox
  apply (hb p u _ L hbox).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha L hL _ u Z ρ hZ hρ hsmall (fun x hx => hbox (x+u) hx)) hB

end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicMixedCoeffs (f : TernaryCubic K) : Fin 10 → mixedSpace K :=
  fun i => mixedEmbedding K (f.coordinates i)

theorem cubicMixedCoeffs_injective : Function.Injective (cubicMixedCoeffs (K:=K)) := by
  intro f g h
  have hc : f.coordinates=g.coordinates := funext fun i => mixedEmbedding_injective K (congrFun h i)
  rw [← TernaryCubic.ofCoordinates_coordinates f,← TernaryCubic.ofCoordinates_coordinates g,hc]

def cubicAffinePointSet (q : CubicAdelicClass K)
    (L : Submodule ℤ (CubicArchCoordIndex K → ℝ)) (u : CubicArchCoordIndex K → ℝ)
    (U : Set (Fin 10 → mixedSpace K)) : Set (TernaryCubic K) :=
  {f | cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f) ∧
    cubicArchCoordinates K (cubicMixedCoeffs f) - u ∈ L ∧ cubicMixedCoeffs f ∈ U}

theorem cubicAffinePointSet_card (q : CubicAdelicClass K)
    (L : Submodule ℤ (CubicArchCoordIndex K → ℝ)) (hL : L ≤ cubicCoordinateLattice q)
    (u : CubicArchCoordIndex K → ℝ) (hu : u ∈ cubicCoordinateLattice q)
    (U : Set (Fin 10 → mixedSpace K)) :
    Nat.card (cubicAffinePointSet q L u U) =
      Nat.card {x // x ∈ L ∧ (cubicArchCoordinates K).symm (x+u) ∈ U} := by
  let f : cubicAffinePointSet q L u U → {x // x ∈ L ∧ (cubicArchCoordinates K).symm (x+u) ∈ U} :=
    fun p => ⟨cubicArchCoordinates K (cubicMixedCoeffs p.val)-u,p.property.2.1,
      by rw [sub_add_cancel,ContinuousLinearEquiv.symm_apply_apply]; exact p.property.2.2⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro p r h
    apply Subtype.ext
    exact cubicMixedCoeffs_injective ((cubicArchCoordinates K).injective
      (sub_left_inj.mp <| congrArg Subtype.val h))
  · intro x
    have hx := (cubicCoordinateLattice q).add_mem (hL x.property.1) hu
    obtain ⟨g,hg,he⟩ := (cubicCoordinateLattice_mem q _).mp hx
    change cubicArchCoordinates K (cubicMixedCoeffs g) = x.val+u at he
    refine ⟨⟨g,hg,by rw [he,add_sub_cancel_right]; exact x.property.1,?_⟩,Subtype.ext ?_⟩
    · rw [←(cubicArchCoordinates K).symm_apply_apply (cubicMixedCoeffs g),he]
      exact x.property.2
    · change cubicArchCoordinates K (cubicMixedCoeffs g)-u = x.val
      rw [he,add_sub_cancel_right]

theorem cubicAffinePointSet_volume (u : CubicArchCoordIndex K → ℝ)
    (U : Set (Fin 10 → mixedSpace K)) :
    volume.real {x | (cubicArchCoordinates K).symm (x+u) ∈ U}=volume.real U := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 10→mixedSpace K) := Pi.borelSpace
  have hmp : MeasurePreserving ((cubicArchCoordinates K).toHomeomorph.toMeasurableEquiv) :=
    cubicArchCoordinates_measurePreserving
  have hm := hmp.symm.measure_preimage_emb
    (cubicArchCoordinates K).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding U
  change volume.real ((fun x => x+u) ⁻¹' ((cubicArchCoordinates K).symm ⁻¹' U))=_
  rw [Measure.real_def,Measure.real_def,measure_preimage_add_right]
  exact congrArg ENNReal.toReal hm

theorem cubicCoordinateSublattice_covolume (q : CubicAdelicClass K)
    (L : Submodule ℤ (CubicArchCoordIndex K → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L ≤ cubicCoordinateLattice q) :
    ZLattice.covolume L = (L.toAddSubgroup.relIndex (cubicCoordinateLattice q).toAddSubgroup:ℝ) *
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^10 := by
  rw [←cubicCoordinateLattice_covolume q]
  exact (div_eq_iff (ZLattice.covolume_ne_zero (cubicCoordinateLattice q))).mp
    (ZLattice.covolume_div_covolume_eq_relIndex _ _ hL)

theorem cubicAffinePointSet_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (q : CubicAdelicClass K) (R : ℝ) (hR : 1 ≤ R)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Fin 10 → mixedSpace K)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Submodule ℤ (CubicArchCoordIndex K → ℝ))
      [DiscreteTopology L] [IsZLattice ℝ L], L ≤ cubicCoordinateLattice q →
      ∀ (p : P) (u : CubicArchCoordIndex K → ℝ), u ∈ cubicCoordinateLattice q →
      ∀ Z ρ : ℝ, 1 ≤ Z → 0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
      (∀ y, (∃ w, F ((p,y),w)) → ∀ i, ‖y i‖ ≤ R * Z^(cubicBoxExponent K ρ)) →
      let U := {y | ∃ w, F ((p,y),w)}
      |(Nat.card (cubicAffinePointSet q L u U):ℝ) - volume.real U /
        ((L.toAddSubgroup.relIndex (cubicCoordinateLattice q).toAddSubgroup:ℝ) *
          (ZLattice.covolume (mixedEmbedding.integerLattice K))^10)| ≤ C * Z^(5/6-cubicLatticeSaving K) := by
  let l : (P × (CubicArchCoordIndex K → ℝ)) × W →ₗ[ℝ] (P × (Fin 10 → mixedSpace K)) × W :=
    (LinearMap.id.prodMap (cubicArchCoordinates K).symm.toLinearMap).prodMap LinearMap.id
  obtain ⟨C,hC,hh⟩ := cubicProjectedDiscrepancy hBW q R hR _ (hF.comp l)
  refine ⟨C,hC,?_⟩
  intro L _ _ hL p u hu Z ρ hZ hρ hsmall hbox U
  have hb (x : CubicArchCoordIndex K → ℝ) (hx : ∃ w, F (l ((p,x),w))) (i : CubicArchCoordIndex K) :
      |x i| ≤ R * Z^(cubicBoxExponent K ρ) := by
    have he := cubicArchCoordinates_bound ((cubicArchCoordinates K).symm x) i
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    exact he.trans (hbox ((cubicArchCoordinates K).symm x) hx i.1)
  rw [cubicAffinePointSet_card q L hL u hu,← cubicCoordinateSublattice_covolume q L hL,
    ← cubicAffinePointSet_volume u U]
  exact hh L hL p u Z ρ hZ hρ hsmall hb

end SelmerRank

namespace SelmerRank
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

variable (q : CubicAdelicClass K) (S : Finset (FinitePrime K)) (n : S → ℕ)

def cubicCoordEmbedding : (Fin 10 → K) →+ (CubicArchCoordIndex K → ℝ) where
  toFun x := cubicArchCoordinates K (fun i => mixedEmbedding K (x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [←map_add]
    congr 1
    funext i
    simp

theorem cubicCoordEmbedding_injective : Function.Injective (cubicCoordEmbedding (K:=K)) := by
  intro x y hxy
  have he : (fun i => mixedEmbedding K (x i))=(fun i => mixedEmbedding K (y i)) :=
    (cubicArchCoordinates K).injective hxy
  exact funext fun i => mixedEmbedding_injective K (congrFun he i)

def cubicTwistedCoordinates :
    GlobalTwistedVectors (cubicNormalizedVectorChange q) ≃ cubicCoordinateLattice q :=
  let e : GlobalTwistedVectors (cubicNormalizedVectorChange q) → cubicCoordinateLattice q :=
    fun x => ⟨cubicCoordEmbedding x.val,(cubicCoordinateLattice_mem q _).mpr
      ⟨TernaryCubic.ofCoordinates x.val,(cubicNormalizedTwistedEquiv q).symm x |>.property,
        by rw [TernaryCubic.coordinates_ofCoordinates]; rfl⟩⟩
  Equiv.ofBijective e (by
    constructor
    · exact fun x y h => Subtype.ext (cubicCoordEmbedding_injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨f,hf,he⟩ := (cubicCoordinateLattice_mem q x.val).mp x.property
      exact ⟨cubicNormalizedTwistedEquiv q ⟨f,hf⟩,Subtype.ext he⟩)

theorem cubicTwistedCoordinates_symm_apply (x : cubicCoordinateLattice q) :
    cubicCoordEmbedding ((cubicTwistedCoordinates q).symm x).val = x.val :=
  congrArg Subtype.val ((cubicTwistedCoordinates q).apply_symm_apply x)

theorem cubicTwistedCoordinates_symm_add (x y : cubicCoordinateLattice q) :
    ((cubicTwistedCoordinates q).symm (x+y)).val =
      ((cubicTwistedCoordinates q).symm x).val+((cubicTwistedCoordinates q).symm y).val := by
  apply cubicCoordEmbedding_injective
  rw [map_add cubicCoordEmbedding,cubicTwistedCoordinates_symm_apply,cubicTwistedCoordinates_symm_apply,
    cubicTwistedCoordinates_symm_apply]
  rfl

def cubicCoordinateResidue :
    (cubicCoordinateLattice q) →+ TwistedResidueTuple S n 10 where
  toFun x := twistedGlobalResidue (cubicNormalizedVectorChange q) S n ((cubicTwistedCoordinates q).symm x)
  map_zero' := by
    have he : ((cubicTwistedCoordinates q).symm 0).val=0 := cubicCoordEmbedding_injective
      ((cubicTwistedCoordinates_symm_apply q 0).trans (map_zero cubicCoordEmbedding).symm)
    funext v i
    let y := (twistedVectorEquiv (cubicNormalizedVectorChange q)).symm
      (twistedDiagonal _ ((cubicTwistedCoordinates q).symm 0)) v.val i
    have hy : y = 0 := by
      apply Subtype.ext
      change cubicNormalizedVectorChange q v.val
        (fun j => algebraMap K (LocalField v.val) (((cubicTwistedCoordinates q).symm 0).val j)) i = 0
      simp [he,show (fun _ : Fin 10 => (0:LocalField v.val))=0 from rfl]
    change Ideal.Quotient.mk (localResidueIdeal v.val (n v)) y = 0
    rw [hy,map_zero]
  map_add' x y := by
    funext v i
    let z (t : cubicCoordinateLattice q) := (twistedVectorEquiv (cubicNormalizedVectorChange q)).symm
      (twistedDiagonal _ ((cubicTwistedCoordinates q).symm t)) v.val i
    have hz : z (x+y)=z x + z y := by
      apply Subtype.ext
      let p (t : cubicCoordinateLattice q) := fun j =>
        algebraMap K (LocalField v.val) (((cubicTwistedCoordinates q).symm t).val j)
      have he : p (x+y)=p x+p y := by
        funext j
        simp [p,cubicTwistedCoordinates_symm_add]
      change cubicNormalizedVectorChange q v.val (p (x+y)) i =
        cubicNormalizedVectorChange q v.val (p x) i+cubicNormalizedVectorChange q v.val (p y) i
      rw [he,map_add]
      rfl
    let π := Ideal.Quotient.mk (localResidueIdeal v.val (n v))
    change π (z (x+y))=π (z x)+π (z y)
    rw [hz,map_add]

theorem cubicCoordinateResidue_surjective : Function.Surjective (cubicCoordinateResidue q S n) :=
  (cubicNormalizedTwistedResidue_surjective q S n).comp (cubicTwistedCoordinates q).symm.surjective

end SelmerRank

namespace SelmerRank
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

variable (q : CubicAdelicClass K) (S : Finset (FinitePrime K)) (n : S → ℕ)

abbrev cubicResidueLattice :=
  residueKernelLattice (cubicCoordinateLattice q) (cubicCoordinateResidue q S n)

theorem cubicResidueLattice_relIndex :
    (cubicResidueLattice q S n).toAddSubgroup.relIndex (cubicCoordinateLattice q).toAddSubgroup =
      Nat.card (TwistedResidueTuple S n 10) :=
  residueKernelLattice_relIndex _ _ (cubicCoordinateResidue_surjective q S n)

def cubicResidueArchPointSet (r : TwistedResidueTuple S n 10) (U : Set (Fin 10 → mixedSpace K)) :
    Set (TernaryCubic K) :=
  {f | ∃ hf : cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f),
    twistedGlobalResidue (cubicNormalizedVectorChange q) S n
      (cubicNormalizedTwistedEquiv q ⟨f,hf⟩) = r ∧ cubicMixedCoeffs f ∈ U}

theorem cubicResidueArchPointSet_eq (r : TwistedResidueTuple S n 10)
    (u : cubicCoordinateLattice q) (hu : cubicCoordinateResidue q S n u=r)
    (U : Set (Fin 10 → mixedSpace K)) :
    cubicResidueArchPointSet q S n r U = cubicAffinePointSet q (cubicResidueLattice q S n) u.val U := by
  have he (f : TernaryCubic K)
      (hf : cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f)) :
      cubicArchCoordinates K (cubicMixedCoeffs f)-u.val ∈ cubicResidueLattice q S n ↔
      twistedGlobalResidue (cubicNormalizedVectorChange q) S n (cubicNormalizedTwistedEquiv q ⟨f,hf⟩) = r := by
    let z := cubicNormalizedTwistedEquiv q ⟨f,hf⟩
    let x := cubicTwistedCoordinates q z
    change x.val-u.val ∈ residueKernelLattice _ (cubicCoordinateResidue q S n) ↔
      twistedGlobalResidue _ S n z = r
    rw [residueKernelLattice_sub_mem,hu]
    change twistedGlobalResidue _ S n ((cubicTwistedCoordinates q).symm (cubicTwistedCoordinates q z)) = r ↔ _
    rw [Equiv.symm_apply_apply]
  ext f
  constructor
  · rintro ⟨hf,hr,hU⟩
    exact ⟨hf,(he f hf).mpr hr,hU⟩
  · rintro ⟨hf,hr,hU⟩
    exact ⟨hf,(he f hf).mp hr,hU⟩

end SelmerRank

namespace SelmerRank
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

/-- For each literal transformed residue condition this is the discrepancy
against the actual product Haar cylinder, with the covolume of the
normalized coefficient lattice and one constant for all precisions. -/
theorem cubicResidueArchPointSet_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (q : CubicAdelicClass K) (R : ℝ) (hR : 1 ≤ R)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Fin 10 → mixedSpace K)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n 10)
      (p : P) (Z ρ : ℝ), 1 ≤ Z → 0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
      (∀ y, (∃ w, F ((p,y),w)) → ∀ i, ‖y i‖ ≤ R * Z^(cubicBoxExponent K ρ)) →
      let U := {y | ∃ w, F ((p,y),w)}
      let β := cubicNormalizedVectorChange q
      |(Nat.card (cubicResidueArchPointSet q S n r U):ℝ) -
        (volume.real U / ZLattice.covolume (cubicCoefficientLattice q)) *
          (twistedVectorLaw β).real (twistedResidue β S n ⁻¹' {r})| ≤
        C * Z^(5/6-cubicLatticeSaving K) := by
  obtain ⟨C,hC,hh⟩ := cubicAffinePointSet_discrepancy hBW q R hR F hF
  refine ⟨C,hC,?_⟩
  intro S n r p Z ρ hZ hρ hsmall hbox U β
  let _ := twistedResidueTuple_finite S n 10
  obtain ⟨u,hu⟩ := cubicCoordinateResidue_surjective q S n r
  have he := hh (cubicResidueLattice q S n) (residueKernelLattice_le _ _)
    p u.val u.property Z ρ hZ hρ hsmall hbox
  dsimp only at he
  rw [cubicResidueLattice_relIndex] at he
  rw [cubicResidueArchPointSet_eq q S n r u hu,twistedResidue_mass_eq_card_inv,
    cubicCoefficientLattice_covolume,←div_eq_mul_inv,div_div,mul_comm _ (Nat.card (TwistedResidueTuple S n 10):ℝ)]
  exact he

end SelmerRank
