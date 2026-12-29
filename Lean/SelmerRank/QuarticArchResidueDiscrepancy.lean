import SelmerRank.QuarticNormalizedCovolume
import SelmerRank.ArchCoordinates
import SelmerRank.BarroeroWidmer

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Set
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticArchCoordIndex (K : Type) [Field K] [NumberField K] := Σ _ : Fin 5, index K

def quarticArchStdBasis (K : Type) [Field K] [NumberField K] :
    Basis (QuarticArchCoordIndex K) ℝ (Fin 5 → mixedSpace K) := Pi.basis (fun _ => stdBasis K)

def quarticArchCoordinates (K : Type) [Field K] [NumberField K] :
    (Fin 5 → mixedSpace K) ≃L[ℝ] (QuarticArchCoordIndex K → ℝ) := (quarticArchStdBasis K).equivFunL

theorem quarticArchCoordIndex_card :
    Fintype.card (QuarticArchCoordIndex K) = 5 * Module.finrank ℚ K := by
  simp only [QuarticArchCoordIndex,Fintype.card_sigma,archCoordinates_index_card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

instance quarticArchCoordIndex_nonempty : Nonempty (QuarticArchCoordIndex K) :=
  Fintype.card_pos_iff.mp (by rw [quarticArchCoordIndex_card]; exact Nat.mul_pos (by decide) Module.finrank_pos)

theorem quarticArchStdBasis_volume : volume (ZSpan.fundamentalDomain (quarticArchStdBasis K)) = 1 := by
  have he : ZSpan.fundamentalDomain (quarticArchStdBasis K) =
      Set.pi univ (fun _ : Fin 5 => ZSpan.fundamentalDomain (stdBasis K)) := by
    ext x
    rw [ZSpan.mem_fundamentalDomain,Set.mem_pi]
    simp only [quarticArchStdBasis,Sigma.forall,Pi.basis_repr,Set.mem_univ,true_implies,ZSpan.mem_fundamentalDomain]
  rw [he,volume_pi_pi]
  simp [volume_fundamentalDomain_stdBasis]

theorem quarticArchCoordinates_measurePreserving :
    MeasurePreserving (quarticArchCoordinates K) volume volume := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 5→mixedSpace K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin 5→mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 5=>(volume : Measure (mixedSpace K)))
  refine ⟨(quarticArchCoordinates K).continuous.measurable,?_⟩
  have he : (quarticArchStdBasis K).addHaar = (volume : Measure (Fin 5 → mixedSpace K)) := by
    rw [Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
      ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (quarticArchStdBasis K) volume),quarticArchStdBasis_volume]
  rw [← he,Basis.map_addHaar]
  have hb : (quarticArchStdBasis K).map (quarticArchCoordinates K).toLinearEquiv =
      Pi.basisFun ℝ (QuarticArchCoordIndex K) := by
    ext i j
    simp [quarticArchCoordinates,Basis.equivFunL,Pi.single_apply,eq_comm]
  rw [hb,Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
    ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (Pi.basisFun ℝ (QuarticArchCoordIndex K)) volume),
    ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

theorem quarticArchCoordinates_bound (p : Fin 5 → mixedSpace K) (i : QuarticArchCoordIndex K) :
    |quarticArchCoordinates K p i| ≤ ‖p i.1‖ := by
  obtain ⟨i,j⟩ := i
  change |(Pi.basis (fun _ : Fin 5 => stdBasis K)).repr p ⟨i,j⟩| ≤ _
  rw [Pi.basis_repr]
  exact archCoordinates_left_bound (p i,p i) j

def quarticCoordinateLattice (q : QuarticAdelicClass K) :
    Submodule ℤ (QuarticArchCoordIndex K → ℝ) :=
  ZLattice.comap ℝ (quarticCoefficientLattice q) (quarticArchCoordinates K).symm.toLinearMap

instance quarticCoordinateLattice_discrete (q : QuarticAdelicClass K) :
    DiscreteTopology (quarticCoordinateLattice q) :=
  inferInstanceAs (DiscreteTopology
    (ZLattice.comap ℝ (quarticCoefficientLattice q) (quarticArchCoordinates K).symm.toLinearMap))

instance quarticCoordinateLattice_isZLattice (q : QuarticAdelicClass K) :
    IsZLattice ℝ (quarticCoordinateLattice q) :=
  inferInstanceAs (IsZLattice ℝ
    (ZLattice.comap ℝ (quarticCoefficientLattice q) (quarticArchCoordinates K).symm.toLinearMap))

theorem quarticCoordinateLattice_covolume (q : QuarticAdelicClass K) :
    ZLattice.covolume (quarticCoordinateLattice q) =
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^5 := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 5→mixedSpace K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin 5→mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 5=>(volume : Measure (mixedSpace K)))
  have hmp : MeasurePreserving ((quarticArchCoordinates K).toHomeomorph.toMeasurableEquiv) :=
    quarticArchCoordinates_measurePreserving
  rw [quarticCoordinateLattice,ZLattice.covolume_comap _ _ _ hmp.symm,quarticCoefficientLattice_covolume]

theorem quarticCoordinateLattice_mem (q : QuarticAdelicClass K) (x : QuarticArchCoordIndex K → ℝ) :
    x ∈ quarticCoordinateLattice q ↔ ∃ f : BinaryQuartic K,
      quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) ∧
        quarticArchCoordinates K (fun i => mixedEmbedding K (f.coeffs i)) = x := by
  change (quarticArchCoordinates K).symm x ∈ quarticCoefficientLattice q ↔ _
  rw [quarticCoefficientLattice_mem]
  simp only [ContinuousLinearEquiv.eq_symm_apply]

theorem quarticCoordinateLattice_separation (q : QuarticAdelicClass K) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ x ∈ quarticCoordinateLattice q,
      x ≠ 0 → d ≤ euclideanCoordinateNorm x := by
  let L := quarticCoordinateLattice q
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

def quarticLatticeSaving (K : Type) [Field K] [NumberField K] : ℝ :=
  1/(12*(Module.finrank ℚ K:ℝ))

def quarticBoxExponent (K : Type) [Field K] [NumberField K] (ρ : ℝ) : ℝ :=
  (1/6+ρ)/(Module.finrank ℚ K:ℝ)

theorem quarticLatticeSaving_pos : 0 < quarticLatticeSaving K := by
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unfold quarticLatticeSaving
  positivity

/-- A slightly smaller torus cutoff lets us count in the original coordinates.
Every proper coordinate projection of the enlarged isotropic box has the
required saving, uniformly in the congruence sublattice and the translate. -/
theorem quarticBoxExponent_proper {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : 5*ρ ≤ quarticLatticeSaving K) {k : ℕ}
    (hk : k < Fintype.card (QuarticArchCoordIndex K)) :
    quarticBoxExponent K ρ * (k:ℝ) ≤ 5/6-quarticLatticeSaving K := by
  rw [quarticArchCoordIndex_card] at hk
  have hk' : (k:ℝ)+1 ≤ 5*(Module.finrank ℚ K:ℝ) := by exact_mod_cast hk
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unfold quarticLatticeSaving at hsmall ⊢
  unfold quarticBoxExponent
  field_simp at hsmall ⊢
  nlinarith [mul_le_mul_of_nonneg_left hk' hρ]

theorem quarticBox_widths {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = Fintype.card (QuarticArchCoordIndex K)) (R Z d ρ : ℝ) (hR : 1 ≤ R) (hZ : 1 ≤ Z)
    (hd : 0 < d) (hd' : d ≤ 1) (hρ : 0 ≤ ρ) (hsmall : 5*ρ ≤ quarticLatticeSaving K) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ),
      (∏ _i ∈ S, 2*(R*Z^(quarticBoxExponent K ρ)))/d^S.card) ≤
      (2:ℝ)^(Fintype.card ι)*
        ((2*R/d)^(Fintype.card ι)*Z^(5/6-quarticLatticeSaving K)) := by
  let B := (2*R/d)^(Fintype.card ι)*Z^(5/6-quarticLatticeSaving K)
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
      rw [Finset.prod_const,←div_pow,show 2*(R*Z^(quarticBoxExponent K ρ))/d=
        2*R/d*Z^(quarticBoxExponent K ρ) by ring,mul_pow,←Real.rpow_mul_natCast (by linarith : 0 ≤ Z)]
      refine mul_le_mul (pow_le_pow_right₀ ?_ hc.le)
        (Real.rpow_le_rpow_of_exponent_le hZ (quarticBoxExponent_proper hρ hsmall (hc.trans_eq hι)))
        (Real.rpow_nonneg (by linarith) _) (by positivity)
      exact (le_div_iff₀ hd).mpr (by linarith)
    _ = (S.card:ℝ)*B := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
      have h := Finset.card_le_card (Finset.filter_subset (fun S : Finset ι => S ≠ Finset.univ)
        (Finset.univ : Finset ι).powerset)
      rw [Finset.card_powerset,Finset.card_univ] at h
      exact_mod_cast h

theorem quarticProjectedLatticeError (q : QuarticAdelicClass K) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Submodule ℤ (QuarticArchCoordIndex K → ℝ))
      [DiscreteTopology L] [IsZLattice ℝ L], L ≤ quarticCoordinateLattice q →
      ∀ (U : Set (QuarticArchCoordIndex K → ℝ)) (u : QuarticArchCoordIndex K → ℝ)
        (Z ρ : ℝ), 1 ≤ Z → 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
        (∀ x ∈ U, ∀ i, |x i + u i| ≤ R * Z^(quarticBoxExponent K ρ)) →
          projectedLatticeError L U ≤ C*Z^(5/6-quarticLatticeSaving K) := by
  obtain ⟨d,hd,hd',hsep⟩ := quarticCoordinateLattice_separation q
  refine ⟨(2:ℝ)^(Fintype.card (QuarticArchCoordIndex K))*
    (2*R/d)^(Fintype.card (QuarticArchCoordIndex K)),by positivity,?_⟩
  intro L _ _ hL U u Z ρ hZ hρ hsmall hbox
  let r := R * Z^(quarticBoxExponent K ρ)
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
  have he (i) : b i-l i = 2*(R * Z^(quarticBoxExponent K ρ)) := by dsimp [l,b,r]; ring
  simp only [he]
  rw [mul_assoc ((2:ℝ)^(Fintype.card (QuarticArchCoordIndex K)))]
  exact quarticBox_widths (K:=K) (ι:=QuarticArchCoordIndex K) rfl R Z d ρ hR hZ hd hd' hρ hsmall

end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Barroero and Widmer, IMRN 2014, 4932–4957, Theorem 1.3, author's
version p. 5, https://www.ma.rhul.ac.uk/mwidmer/Publications/Omincount_final.pdf#page=5 .
The same assertion as BarroeroWidmerInput for a graph given in RealExpRegion
followed by one finite-dimensional existential projection, hence still
definable in the o-minimal real exponential structure. Choose real bases for
the parameters and witnesses, and add an unused real parameter if necessary.
The projected fibers are required to be bounded. -/
def BarroeroWidmerProjectionInput : Prop :=
  ∀ (ι P W : Type) [Fintype ι] [Nonempty ι]
    [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (ι → ℝ)) × W → Prop), RealExpRegion _ F →
    (∀ t : P, Bornology.IsBounded {x | ∃ w, F ((t,x),w)}) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : P) (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
      latticeDiscrepancy L {x | ∃ w, F ((t,x),w)} ≤ C*projectedLatticeError L {x | ∃ w, F ((t,x),w)}

theorem BarroeroWidmerProjectionInput.basic (h : BarroeroWidmerProjectionInput) :
    BarroeroWidmerInput := by
  intro ι P _ _ _ _ _ F hF hb
  let f := LinearMap.fst ℝ (P × (ι → ℝ)) ℝ
  have hj (t : P) : {x | ∃ w, F (f ((t,x),w))} = {x | F (t,x)} := by
    ext
    simp [f]
  have hh := h ι P ℝ (fun z => F (f z)) (hF.comp f) (fun t => by rw [hj]; exact hb t)
  simp_rw [hj] at hh
  exact hh

section
variable {ι P W : Type} [Fintype ι] [Nonempty ι]
    [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- The translate and clipping radius belong to the parameter. Clipping
ensures boundedness even when the supplied parameters are off the chart. -/
theorem BarroeroWidmerProjectionInput.translated (h : BarroeroWidmerProjectionInput)
    (F : (P × (ι → ℝ)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P) (u : ι → ℝ) (b : ℝ)
      (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ x : ι → ℝ, (∃ w, F ((p,x),w)) → ∀ i, |x i| ≤ b) →
      latticeDiscrepancy L {x | ∃ w, F ((p,x+u),w)} ≤ C*projectedLatticeError L {x | ∃ w, F ((p,x+u),w)} := by
  let P' := P × (ι → ℝ) × ℝ
  let E := (P' × (ι → ℝ)) × W
  let l : E →ₗ[ℝ] (P × (ι → ℝ)) × W :=
    { toFun := fun z => ((z.1.1.1,z.1.2+z.1.1.2.1),z.2)
      map_add' := by intros; simp [E,P',add_add_add_comm]
      map_smul' := by intros; simp [E,P',smul_add] }
  let G := fun z : E => F (l z) ∧ ∀ i, |z.1.2 i + z.1.1.2.1 i| ≤ z.1.1.2.2
  have hg : RealExpRegion E G := by
    apply (hF.comp l).and
    apply RealExpRegion.all
    intro i
    let r : E →ₗ[ℝ] ℝ :=
      { toFun := fun z => z.1.1.2.2
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let c : E →ₗ[ℝ] ℝ :=
      { toFun := fun z => z.1.2 i + z.1.1.2.1 i
        map_add' := by intros; simp [E,P',add_add_add_comm]
        map_smul' := by intros; simp [E,P',mul_add] }
    exact RealExpRegion.le (RealExpScalar.linear c).abs (RealExpScalar.linear r)
  have hb (t : P') : Bornology.IsBounded {x | ∃ w, G ((t,x),w)} := by
    apply (isCompact_univ_pi (fun i : ι => isCompact_Icc
      (a := -(t.2.1 i)-t.2.2) (b := -(t.2.1 i)+t.2.2))).isBounded.subset
    rintro x ⟨w,_,hx⟩ i _
    have hi : |x i+t.2.1 i| ≤ t.2.2 := hx i
    rw [abs_le] at hi
    exact ⟨by linarith,by linarith⟩
  obtain ⟨C,hC,hh⟩ := h ι P' W G hg hb
  refine ⟨C,hC,?_⟩
  intro p u b L _ _ hbox
  have he : {x | ∃ w, G (((p,u,b),x),w)} = {x | ∃ w, F ((p,x+u),w)} := by
    ext x
    constructor
    · rintro ⟨w,hw,_⟩
      exact ⟨w,hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨w,hw,hbox (x+u) ⟨w,hw⟩⟩
  rw [←he]
  exact hh (p,u,b) L

end

theorem quarticProjectedDiscrepancy (hBW : BarroeroWidmerProjectionInput)
    (q : QuarticAdelicClass K) (R : ℝ) (hR : 1 ≤ R)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (QuarticArchCoordIndex K → ℝ)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Submodule ℤ (QuarticArchCoordIndex K → ℝ))
      [DiscreteTopology L] [IsZLattice ℝ L], L ≤ quarticCoordinateLattice q →
      ∀ (p : P) (u : QuarticArchCoordIndex K → ℝ) (Z ρ : ℝ), 1 ≤ Z →
      0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      (∀ x, (∃ w, F ((p,x),w)) → ∀ i, |x i| ≤ R * Z^(quarticBoxExponent K ρ)) →
      latticeDiscrepancy L {x | ∃ w, F ((p,x+u),w)} ≤ C * Z^(5/6-quarticLatticeSaving K) := by
  obtain ⟨B,hB,hb⟩ := hBW.translated F hF
  obtain ⟨A,hA,ha⟩ := quarticProjectedLatticeError q R hR
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  intro L _ _ hL p u Z ρ hZ hρ hsmall hbox
  apply (hb p u _ L hbox).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha L hL _ u Z ρ hZ hρ hsmall (fun x hx => hbox (x+u) hx)) hB

end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticMixedCoeffs (f : BinaryQuartic K) : Fin 5 → mixedSpace K :=
  fun i => mixedEmbedding K (f.coeffs i)

theorem quarticMixedCoeffs_injective : Function.Injective (quarticMixedCoeffs (K:=K)) := by
  intro f g h
  have hc : f.coeffs=g.coeffs := funext fun i => mixedEmbedding_injective K (congrFun h i)
  rw [← BinaryQuartic.ofCoeffs_coeffs f,← BinaryQuartic.ofCoeffs_coeffs g,hc]

def quarticAffinePointSet (q : QuarticAdelicClass K)
    (L : Submodule ℤ (QuarticArchCoordIndex K → ℝ)) (u : QuarticArchCoordIndex K → ℝ)
    (U : Set (Fin 5 → mixedSpace K)) : Set (BinaryQuartic K) :=
  {f | quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) ∧
    quarticArchCoordinates K (quarticMixedCoeffs f) - u ∈ L ∧ quarticMixedCoeffs f ∈ U}

theorem quarticAffinePointSet_card (q : QuarticAdelicClass K)
    (L : Submodule ℤ (QuarticArchCoordIndex K → ℝ)) (hL : L ≤ quarticCoordinateLattice q)
    (u : QuarticArchCoordIndex K → ℝ) (hu : u ∈ quarticCoordinateLattice q)
    (U : Set (Fin 5 → mixedSpace K)) :
    Nat.card (quarticAffinePointSet q L u U) =
      Nat.card {x // x ∈ L ∧ (quarticArchCoordinates K).symm (x+u) ∈ U} := by
  let f : quarticAffinePointSet q L u U → {x // x ∈ L ∧ (quarticArchCoordinates K).symm (x+u) ∈ U} :=
    fun p => ⟨quarticArchCoordinates K (quarticMixedCoeffs p.val)-u,p.property.2.1,
      by rw [sub_add_cancel,ContinuousLinearEquiv.symm_apply_apply]; exact p.property.2.2⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro p r h
    apply Subtype.ext
    exact quarticMixedCoeffs_injective ((quarticArchCoordinates K).injective
      (sub_left_inj.mp <| congrArg Subtype.val h))
  · intro x
    have hx := (quarticCoordinateLattice q).add_mem (hL x.property.1) hu
    obtain ⟨g,hg,he⟩ := (quarticCoordinateLattice_mem q _).mp hx
    change quarticArchCoordinates K (quarticMixedCoeffs g) = x.val+u at he
    refine ⟨⟨g,hg,by rw [he,add_sub_cancel_right]; exact x.property.1,?_⟩,Subtype.ext ?_⟩
    · rw [←(quarticArchCoordinates K).symm_apply_apply (quarticMixedCoeffs g),he]
      exact x.property.2
    · change quarticArchCoordinates K (quarticMixedCoeffs g)-u = x.val
      rw [he,add_sub_cancel_right]

theorem quarticAffinePointSet_volume (u : QuarticArchCoordIndex K → ℝ)
    (U : Set (Fin 5 → mixedSpace K)) :
    volume.real {x | (quarticArchCoordinates K).symm (x+u) ∈ U}=volume.real U := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 5→mixedSpace K) := Pi.borelSpace
  have hmp : MeasurePreserving ((quarticArchCoordinates K).toHomeomorph.toMeasurableEquiv) :=
    quarticArchCoordinates_measurePreserving
  have hm := hmp.symm.measure_preimage_emb
    (quarticArchCoordinates K).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding U
  change volume.real ((fun x => x+u) ⁻¹' ((quarticArchCoordinates K).symm ⁻¹' U))=_
  rw [Measure.real_def,Measure.real_def,measure_preimage_add_right]
  exact congrArg ENNReal.toReal hm

theorem quarticCoordinateSublattice_covolume (q : QuarticAdelicClass K)
    (L : Submodule ℤ (QuarticArchCoordIndex K → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L ≤ quarticCoordinateLattice q) :
    ZLattice.covolume L = (L.toAddSubgroup.relIndex (quarticCoordinateLattice q).toAddSubgroup:ℝ) *
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^5 := by
  rw [←quarticCoordinateLattice_covolume q]
  exact (div_eq_iff (ZLattice.covolume_ne_zero (quarticCoordinateLattice q))).mp
    (ZLattice.covolume_div_covolume_eq_relIndex _ _ hL)

theorem quarticAffinePointSet_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (q : QuarticAdelicClass K) (R : ℝ) (hR : 1 ≤ R)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Fin 5 → mixedSpace K)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Submodule ℤ (QuarticArchCoordIndex K → ℝ))
      [DiscreteTopology L] [IsZLattice ℝ L], L ≤ quarticCoordinateLattice q →
      ∀ (p : P) (u : QuarticArchCoordIndex K → ℝ), u ∈ quarticCoordinateLattice q →
      ∀ Z ρ : ℝ, 1 ≤ Z → 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      (∀ y, (∃ w, F ((p,y),w)) → ∀ i, ‖y i‖ ≤ R * Z^(quarticBoxExponent K ρ)) →
      let U := {y | ∃ w, F ((p,y),w)}
      |(Nat.card (quarticAffinePointSet q L u U):ℝ) - volume.real U /
        ((L.toAddSubgroup.relIndex (quarticCoordinateLattice q).toAddSubgroup:ℝ) *
          (ZLattice.covolume (mixedEmbedding.integerLattice K))^5)| ≤ C * Z^(5/6-quarticLatticeSaving K) := by
  let l : (P × (QuarticArchCoordIndex K → ℝ)) × W →ₗ[ℝ] (P × (Fin 5 → mixedSpace K)) × W :=
    (LinearMap.id.prodMap (quarticArchCoordinates K).symm.toLinearMap).prodMap LinearMap.id
  obtain ⟨C,hC,hh⟩ := quarticProjectedDiscrepancy hBW q R hR _ (hF.comp l)
  refine ⟨C,hC,?_⟩
  intro L _ _ hL p u hu Z ρ hZ hρ hsmall hbox U
  have hb (x : QuarticArchCoordIndex K → ℝ) (hx : ∃ w, F (l ((p,x),w))) (i : QuarticArchCoordIndex K) :
      |x i| ≤ R * Z^(quarticBoxExponent K ρ) := by
    have he := quarticArchCoordinates_bound ((quarticArchCoordinates K).symm x) i
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    exact he.trans (hbox ((quarticArchCoordinates K).symm x) hx i.1)
  rw [quarticAffinePointSet_card q L hL u hu,← quarticCoordinateSublattice_covolume q L hL,
    ← quarticAffinePointSet_volume u U]
  exact hh L hL p u Z ρ hZ hρ hsmall hb

end SelmerRank

namespace SelmerRank
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

section
variable {E R : Type} [NormedAddCommGroup E] [AddCommGroup R]
    (L : Submodule ℤ E) (ψ : L →+ R)

def residueKernelLattice : Submodule ℤ E :=
  (ψ.ker.map L.toAddSubgroup.subtype).toIntSubmodule

theorem residueKernelLattice_le : residueKernelLattice L ψ ≤ L := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

theorem residueKernelLattice_mem (x : L) :
    x.val ∈ residueKernelLattice L ψ ↔ ψ x = 0 := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (congrArg ψ (show x=y from Subtype.ext he.symm)).trans hy
  · exact fun h => ⟨x,h,rfl⟩

theorem residueKernelLattice_sub_mem (x u : L) :
    x.val-u.val ∈ residueKernelLattice L ψ ↔ ψ x = ψ u := by
  rw [show x.val-u.val=(x-u:L).val from rfl,residueKernelLattice_mem,map_sub,sub_eq_zero]

theorem residueKernelLattice_relIndex (hs : Function.Surjective ψ) :
    (residueKernelLattice L ψ).toAddSubgroup.relIndex L.toAddSubgroup = Nat.card R := by
  have he : (residueKernelLattice L ψ).toAddSubgroup.addSubgroupOf L.toAddSubgroup = ψ.ker := by
    ext x
    exact residueKernelLattice_mem L ψ x
  rw [AddSubgroup.relIndex,he,AddSubgroup.index_ker]
  exact Nat.card_congr (Equiv.ofBijective (fun y : ψ.range => y.val)
    ⟨Subtype.val_injective,fun r => ⟨⟨r,hs r⟩,rfl⟩⟩)

variable [DiscreteTopology L]
instance residueKernelLattice_discrete : DiscreteTopology (residueKernelLattice L ψ) :=
  DiscreteTopology.of_subset (t := (residueKernelLattice L ψ : Set E)) (s := (L : Set E))
    (inferInstanceAs (DiscreteTopology L))
    (residueKernelLattice_le L ψ)

instance residueKernelLattice_isZLattice [NormedSpace ℝ E] [IsZLattice ℝ L] [Finite R] :
    IsZLattice ℝ (residueKernelLattice L ψ) := by
  let := Fintype.ofFinite R
  constructor
  apply top_unique
  rw [←IsZLattice.span_top (K:=ℝ) (L:=L)]
  apply Submodule.span_le.mpr
  intro x hx
  let y : L := ⟨x,hx⟩
  have hn : (Fintype.card R:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (Submodule.smul_mem_iff _ hn).mp
  apply Submodule.subset_span
  rw [Nat.cast_smul_eq_nsmul]
  exact (residueKernelLattice_mem L ψ (Fintype.card R • y)).mpr
    (by rw [map_nsmul]; exact card_nsmul_eq_zero)

end
end SelmerRank

namespace SelmerRank
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

variable (q : QuarticAdelicClass K) (S : Finset (FinitePrime K)) (n : S → ℕ)

def quarticCoordEmbedding : (Fin 5 → K) →+ (QuarticArchCoordIndex K → ℝ) where
  toFun x := quarticArchCoordinates K (fun i => mixedEmbedding K (x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [←map_add]
    congr 1
    funext i
    simp

theorem quarticCoordEmbedding_injective : Function.Injective (quarticCoordEmbedding (K:=K)) := by
  intro x y hxy
  have he : (fun i => mixedEmbedding K (x i))=(fun i => mixedEmbedding K (y i)) :=
    (quarticArchCoordinates K).injective hxy
  exact funext fun i => mixedEmbedding_injective K (congrFun he i)

def quarticTwistedCoordinates :
    GlobalTwistedVectors (quarticNormalizedVectorChange q) ≃ quarticCoordinateLattice q :=
  let e : GlobalTwistedVectors (quarticNormalizedVectorChange q) → quarticCoordinateLattice q :=
    fun x => ⟨quarticCoordEmbedding x.val,(quarticCoordinateLattice_mem q _).mpr
      ⟨BinaryQuartic.ofCoeffs x.val,(quarticNormalizedTwistedEquiv q).symm x |>.property,
        by rw [BinaryQuartic.coeffs_ofCoeffs]; rfl⟩⟩
  Equiv.ofBijective e (by
    constructor
    · exact fun x y h => Subtype.ext (quarticCoordEmbedding_injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨f,hf,he⟩ := (quarticCoordinateLattice_mem q x.val).mp x.property
      exact ⟨quarticNormalizedTwistedEquiv q ⟨f,hf⟩,Subtype.ext he⟩)

theorem quarticTwistedCoordinates_symm_apply (x : quarticCoordinateLattice q) :
    quarticCoordEmbedding ((quarticTwistedCoordinates q).symm x).val = x.val :=
  congrArg Subtype.val ((quarticTwistedCoordinates q).apply_symm_apply x)

theorem quarticTwistedCoordinates_symm_add (x y : quarticCoordinateLattice q) :
    ((quarticTwistedCoordinates q).symm (x+y)).val =
      ((quarticTwistedCoordinates q).symm x).val+((quarticTwistedCoordinates q).symm y).val := by
  apply quarticCoordEmbedding_injective
  rw [map_add quarticCoordEmbedding,quarticTwistedCoordinates_symm_apply,quarticTwistedCoordinates_symm_apply,
    quarticTwistedCoordinates_symm_apply]
  rfl

def quarticCoordinateResidue :
    (quarticCoordinateLattice q) →+ TwistedResidueTuple S n 5 where
  toFun x := twistedGlobalResidue (quarticNormalizedVectorChange q) S n ((quarticTwistedCoordinates q).symm x)
  map_zero' := by
    have he : ((quarticTwistedCoordinates q).symm 0).val=0 := quarticCoordEmbedding_injective
      ((quarticTwistedCoordinates_symm_apply q 0).trans (map_zero quarticCoordEmbedding).symm)
    funext v i
    let y := (twistedVectorEquiv (quarticNormalizedVectorChange q)).symm
      (twistedDiagonal _ ((quarticTwistedCoordinates q).symm 0)) v.val i
    have hy : y = 0 := by
      apply Subtype.ext
      change quarticNormalizedVectorChange q v.val
        (fun j => algebraMap K (LocalField v.val) (((quarticTwistedCoordinates q).symm 0).val j)) i = 0
      simp [he,show (fun _ : Fin 5 => (0:LocalField v.val))=0 from rfl]
    change Ideal.Quotient.mk (localResidueIdeal v.val (n v)) y = 0
    rw [hy,map_zero]
  map_add' x y := by
    funext v i
    let z (t : quarticCoordinateLattice q) := (twistedVectorEquiv (quarticNormalizedVectorChange q)).symm
      (twistedDiagonal _ ((quarticTwistedCoordinates q).symm t)) v.val i
    have hz : z (x+y)=z x + z y := by
      apply Subtype.ext
      let p (t : quarticCoordinateLattice q) := fun j =>
        algebraMap K (LocalField v.val) (((quarticTwistedCoordinates q).symm t).val j)
      have he : p (x+y)=p x+p y := by
        funext j
        simp [p,quarticTwistedCoordinates_symm_add]
      change quarticNormalizedVectorChange q v.val (p (x+y)) i =
        quarticNormalizedVectorChange q v.val (p x) i+quarticNormalizedVectorChange q v.val (p y) i
      rw [he,map_add]
      rfl
    let π := Ideal.Quotient.mk (localResidueIdeal v.val (n v))
    change π (z (x+y))=π (z x)+π (z y)
    rw [hz,map_add]

theorem quarticCoordinateResidue_surjective : Function.Surjective (quarticCoordinateResidue q S n) :=
  (quarticNormalizedTwistedResidue_surjective q S n).comp (quarticTwistedCoordinates q).symm.surjective

end SelmerRank

namespace SelmerRank
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

variable (q : QuarticAdelicClass K) (S : Finset (FinitePrime K)) (n : S → ℕ)

theorem twistedResidueTuple_finite (d : ℕ) : Finite (TwistedResidueTuple S n d) := by
  let _ (v : S) := localResidueQuotient_finite v.val (n v)
  unfold TwistedResidueTuple
  infer_instance

theorem twistedResidueTuple_card_real (d : ℕ) :
    (Nat.card (TwistedResidueTuple S n d) : ℝ) = ∏ v : S, primeNorm v.val ^ (n v*d) := by
  unfold TwistedResidueTuple
  rw [Nat.card_pi,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [Nat.card_fun,localResidueQuotient_card,Nat.card_eq_fintype_card,Fintype.card_fin,←pow_mul,
    Nat.cast_pow,primeNorm]

theorem twistedResidue_mass_eq_card_inv (d : ℕ) (β : ∀ v : FinitePrime K, LocalVectorChange v d)
    (r : TwistedResidueTuple S n d) :
    (twistedVectorLaw β).real (twistedResidue β S n ⁻¹' {r}) =
      (Nat.card (TwistedResidueTuple S n d) : ℝ)⁻¹ := by
  rw [Measure.real_def,twistedResidue_fiber_mass,ENNReal.toReal_prod,twistedResidueTuple_card_real,
    ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [ENNReal.toReal_ofReal (by unfold primeNorm; positivity),one_div]

abbrev quarticResidueLattice :=
  residueKernelLattice (quarticCoordinateLattice q) (quarticCoordinateResidue q S n)

theorem quarticResidueLattice_relIndex :
    (quarticResidueLattice q S n).toAddSubgroup.relIndex (quarticCoordinateLattice q).toAddSubgroup =
      Nat.card (TwistedResidueTuple S n 5) :=
  residueKernelLattice_relIndex _ _ (quarticCoordinateResidue_surjective q S n)

def quarticResidueArchPointSet (r : TwistedResidueTuple S n 5) (U : Set (Fin 5 → mixedSpace K)) :
    Set (BinaryQuartic K) :=
  {f | ∃ hf : quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f),
    twistedGlobalResidue (quarticNormalizedVectorChange q) S n
      (quarticNormalizedTwistedEquiv q ⟨f,hf⟩) = r ∧ quarticMixedCoeffs f ∈ U}

theorem quarticResidueArchPointSet_eq (r : TwistedResidueTuple S n 5)
    (u : quarticCoordinateLattice q) (hu : quarticCoordinateResidue q S n u=r)
    (U : Set (Fin 5 → mixedSpace K)) :
    quarticResidueArchPointSet q S n r U = quarticAffinePointSet q (quarticResidueLattice q S n) u.val U := by
  have he (f : BinaryQuartic K)
      (hf : quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f)) :
      quarticArchCoordinates K (quarticMixedCoeffs f)-u.val ∈ quarticResidueLattice q S n ↔
      twistedGlobalResidue (quarticNormalizedVectorChange q) S n (quarticNormalizedTwistedEquiv q ⟨f,hf⟩) = r := by
    let z := quarticNormalizedTwistedEquiv q ⟨f,hf⟩
    let x := quarticTwistedCoordinates q z
    change x.val-u.val ∈ residueKernelLattice _ (quarticCoordinateResidue q S n) ↔
      twistedGlobalResidue _ S n z = r
    rw [residueKernelLattice_sub_mem,hu]
    change twistedGlobalResidue _ S n ((quarticTwistedCoordinates q).symm (quarticTwistedCoordinates q z)) = r ↔ _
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
theorem quarticResidueArchPointSet_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (q : QuarticAdelicClass K) (R : ℝ) (hR : 1 ≤ R)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Fin 5 → mixedSpace K)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n 5)
      (p : P) (Z ρ : ℝ), 1 ≤ Z → 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      (∀ y, (∃ w, F ((p,y),w)) → ∀ i, ‖y i‖ ≤ R * Z^(quarticBoxExponent K ρ)) →
      let U := {y | ∃ w, F ((p,y),w)}
      let β := quarticNormalizedVectorChange q
      |(Nat.card (quarticResidueArchPointSet q S n r U):ℝ) -
        (volume.real U / ZLattice.covolume (quarticCoefficientLattice q)) *
          (twistedVectorLaw β).real (twistedResidue β S n ⁻¹' {r})| ≤
        C * Z^(5/6-quarticLatticeSaving K) := by
  obtain ⟨C,hC,hh⟩ := quarticAffinePointSet_discrepancy hBW q R hR F hF
  refine ⟨C,hC,?_⟩
  intro S n r p Z ρ hZ hρ hsmall hbox U β
  let _ := twistedResidueTuple_finite S n 5
  obtain ⟨u,hu⟩ := quarticCoordinateResidue_surjective q S n r
  have he := hh (quarticResidueLattice q S n) (residueKernelLattice_le _ _)
    p u.val u.property Z ρ hZ hρ hsmall hbox
  dsimp only at he
  rw [quarticResidueLattice_relIndex] at he
  rw [quarticResidueArchPointSet_eq q S n r u hu,twistedResidue_mass_eq_card_inv,
    quarticCoefficientLattice_covolume,←div_eq_mul_inv,div_div,mul_comm _ (Nat.card (TwistedResidueTuple S n 5):ℝ)]
  exact he

end SelmerRank
