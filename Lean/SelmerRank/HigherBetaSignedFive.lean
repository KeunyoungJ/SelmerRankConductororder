import SelmerRank.HigherActiveOmitted
import SelmerRank.HigherRetainedActive
import SelmerRank.HigherBetaUpper

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite WeilPairAdmissible
open HigherLocalModels HigherWeilNormalized
attribute [local instance] QuarticPGLChart.completionNormed CoverFive.finite
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {J : Type} [Fintype J]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b ε s : ℝ)
    (hb : 0 < b) (hS : wildPlaces K ⊆ S)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hBW : BarroeroWidmerProjectionInput)
    (k : ℕ) (hk : 0 < k)
    (H : ℝ) (hH : 0 < H)
    (μ : ℝ≥0∞) (hμ : μ ≠ ⊤) (hμ' : μ ≠ 0)
    {P V : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : (P × (Index (n+1) K → ℝ)) × V → Prop)

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 5000] archActionFive
variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (D : ∀ q : Class K, CoverFive q) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (q : Class K) (F : (P × (Index 50 K → ℝ)) × V → Prop) (hF : RealExpRegion _ F)
    (hs : WindowPowers 50 60 (Module.finrank ℚ K) k b ε s)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K 50) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) → (pfaffianScaledDiscriminantData hD).eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) k v) →
      localFive v hD N₀ (chosenContent c) (x v) = localFive v hD N₀ (chosenContent c) (y v))

local instance : MulAction (GroupFive K) (Fin (49+1) → K) := PfaffianAdelicAction.action K

include hInv ha hBW hk hH hμ hμ' hw hF hs hp in
theorem beta_signed_five (hLow : LowFive K) (hS : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
    (empty : P) (hEmpty : region F empty = ∅) :
    ∃ (t : Data 50 K) (C : ℝ), 0 ≤ C ∧
      (∀ v (x : Fin 50 → LocalField v), beta q v • x = twist t v x) ∧
      ∀ Z : ℝ, 1 ≤ Z → ∃ T : Finset (GlobalTwistedVectors (twist t)), ∀ X : ℝ,
      ∀ (x : Retained hC 5 U c S b X Z → Fin 50 → K)
        (r : Retained hC 5 U c S b X Z → Vectors K 50)
        (g : PfaffianWeilBeta.Arch K), g ∈ bodyCoreFive D Z ε q →
      (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) →
      (∀ i v, solubleFive (model (x i) v)) →
      (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) →
      (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)) →
      ∀ (p : J → Labels K 50 k → P) (d : J → P),
      (∀ j l, region F (p j l) ⊆ region F (d j)) →
      (∀ j y, y ∈ region F (d j) → ∃ u ∈ W, ∃ f : Vectors K 50,
        (∀ v i, ‖f v i‖ ≤ H * height K (Real.log Z/60)) ∧
        y = vectorCoords (action actFive g (action actFive u f))) →
      (∀ y : Fin 50 → K, ∀ j, embedding y ∈ region F (d j) →
        ∃ l : Pair K, invFive hD N₀ y 0 = l.val.1 ∧ invFive hD N₀ y 1 = l.val.2) →
      (∀ i, ∀ y : Fin 50 → K, y ∈ MulAction.orbit (GroupFive K) (x i) →
        weightOf (r i) (embed y) g W = ∑ j, if embedding y ∈ region F (d j) then ENNReal.ofReal (a j) else 0) →
      (∀ i, ∀ y : Fin 50 → K, y ∈ MulAction.orbit (GroupFive K) (x i) →
        ∀ z : AdelicVectors K 50, (∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) →
        ∀ j, embedding y ∈ region F (d j) →
        embedding y ∈ region F (p j (labels (pfaffianScaledDiscriminantData hD) k z (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S z)))) →
      ∀ M : ℝ, 0 ≤ M → windowIntegral S a k F (pfaffianScaledDiscriminantData hD)
        (fun v => localFive v hD N₀ (chosenContent c)) p = μ.toReal * M →
      (∀ j z, embedding z.val ∈ region F (d j) → z ∈ T) ∧
      (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFive x r W i q g) ≠ ⊤ ∧
      |(∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFive x r W i q g).toReal - μ.toReal * M| ≤
        μ.toReal * (C * Z^s) + badCount (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t
          (fun v => localFive v hD N₀ (chosenContent c)) a (fun j l => region F (p j l)) (fun j => region F (d j)) (Z^b) x T := by
  obtain ⟨t,L,ht,h,hi,hvol⟩ := latticeFive q
  have hL : ∀ y : Fin 50 → K,
      (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ y))) ↔
      (fun i => mixedEmbedding K (y i)) ∈ lattice L := fun y =>
    (global_integral t (fun v z => beta q v • z) h y).symm.trans (hi y)
  obtain ⟨R,hR,hbox⟩ := real_box_five (D q).B
    (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i)) W hw H hH
  obtain ⟨C,hC',hcore⟩ := active_core (pfaffianScaledDiscriminantData hD) S k t
    (fun v => localFive v hD N₀ (chosenContent c)) F hBW ht L hL hvol R hR (by decide) (by decide)
    (by decide) hF (fun v y => placeWeight_range _ _ _ _ _ _) hk hp b ε s hs a ha μ hμ hμ' empty hEmpty
  refine ⟨t,C,hC',h,fun Z hZ => ?_⟩
  obtain ⟨T,hT⟩ := candidate_box t L hL _ (mul_nonneg (zero_le_one.trans hR)
    (Real.rpow_nonneg (zero_le_one.trans hZ) (boxExponent 60 (Module.finrank ℚ K) ε)))
  refine ⟨T,fun X x r g hg hx hsol hd hr p d hA hB hreg hu hψ M hM₀ hM => ?_⟩
  have hR' := hbox Z ε hZ hs.eps_pos.le g hg
  have hb' (j : J) (y : Index 50 K → ℝ) (hy : y ∈ region F (d j)) :
      ∀ i, |y i| ≤ R * Z^(boxExponent 60 (Module.finrank ℚ K) ε) := by
    obtain ⟨u,hu',f,hf,rfl⟩ := hB j y hy
    exact hR' u hu' f hf
  have ht' (z : GlobalTwistedVectors (twist t)) (j : J) (hj : embedding z.val ∈ region F (d j)) : z ∈ T :=
    (hT z).mpr (hb' j _ hj)
  let A := fun j l => region F (p j l)
  let B := fun j => region F (d j)
  have hsum (T' : Finset (GlobalTwistedVectors (twist t)))
      (hs' : ∀ z j, embedding z.val ∈ B j → z ∈ T') :=
    weighted_transfer_exact (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t
        (fun v => localFive v hD N₀ (chosenContent c)) a A B W g (integralFive q)
        (global_integral t (fun v y => beta q v • y) h) T' hs' x r (fun i => localWeight (x i))
        hd ha (fun v y => placeWeight_range _ _ _ _ _ _) hA (fun i z => hu i z.val)
        (fun i z hz => hψ i z.val hz (globalRecord t z) (fun v => (global_cast t z v).trans (h v _).symm))
        (fun i => retained_active_five hC U c S b X Z hS hcontent hInv hD N₀ q t h hLow i (x i) (hx i) (hsol i))
  refine ⟨fun j z => ht' z j,(hsum T ht').trans_ne ENNReal.ofReal_ne_top,hcore Z hZ p d hA hb' (fun z j hj => ?_) M hM₀ hM _
    _ (bad_count_nonneg _ _ _ _ _ _ _ _ ha _ _ _) ?_⟩
  · obtain ⟨l,hl⟩ := hreg z.val j hj
    exact regular_record_five hInv hD N₀ q t h z l hl
  · intro T' hT'
    have hs' (z : GlobalTwistedVectors (twist t)) (j : J) (hj : embedding z.val ∈ region F (d j)) : z ∈ T' :=
      hT' z (hb' j _ hj)
    let A := fun j l => region F (p j l)
    let B := fun j => region F (d j)
    refine ⟨missedWeight (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t
      (fun v => localFive v hD N₀ (chosenContent c)) a A x T',
      missed_nonneg _ _ _ _ _ _ _ ha (fun v y => placeWeight_range _ _ _ _ _ _) _ _,?_,?_⟩
    · exact (missed_bound _ _ _ _ _ _ _ _ ha (fun v y => placeWeight_range _ _ _ _ _ _) hA _ _ _).trans_eq
        (bad_count_eq _ _ _ _ _ _ _ _ _ _ _ _ hs' ht')
    · exact hsum T' hs'

end Five
end SelmerRank.HigherRecord

