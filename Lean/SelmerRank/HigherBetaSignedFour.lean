import SelmerRank.HigherActiveOmitted
import SelmerRank.HigherRetainedActive
import SelmerRank.HigherBetaUpper

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite WeilPairAdmissible
open HigherLocalModels HigherWeilNormalized
attribute [local instance] QuarticPGLChart.completionNormed CoverFour.finite CoverFive.finite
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

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable (D : ∀ q : Class K, CoverFour q) (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (q : Class K) (F : (P × (Index 20 K → ℝ)) × V → Prop) (hF : RealExpRegion _ F)
    (hs : WindowPowers 20 24 (Module.finrank ℚ K) k b ε s)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K 20) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (quadricDeltaStarData.selectedIdeal S x T) → quadricDeltaStarData.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (quadricDeltaStarData.selectedIdeal S x T) k v) →
      localFour v (chosenContent c) (x v) = localFour v (chosenContent c) (y v))

local instance : MulAction (GroupFour K) (Fin (19+1) → K) := QuadricAdelicAction.action K

include ha hBW hk hH hμ hμ' hw hF hs hp in
theorem beta_signed_four (hLow : LowFour K) (hS : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)
    (empty : P) (hEmpty : region F empty = ∅) :
    ∃ (t : Data 20 K) (C : ℝ), 0 ≤ C ∧
      (∀ v (x : Fin 20 → LocalField v), beta q v • x = twist t v x) ∧
      ∀ Z : ℝ, 1 ≤ Z → ∃ T : Finset (GlobalTwistedVectors (twist t)), ∀ X : ℝ,
      ∀ (x : Retained hC 4 U c S b X Z → Fin 20 → K)
        (r : Retained hC 4 U c S b X Z → Vectors K 20)
        (g : QuadricWeilBeta.Arch K), g ∈ bodyCoreFour D Z ε q →
      (∀ i, invFour (x i) 0 = i.1.val.val.1 ∧ invFour (x i) 1 = i.1.val.val.2) →
      (∀ i v, solubleFour (model (x i) v)) →
      (∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j) →
      (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)) →
      ∀ (p : J → Labels K 20 k → P) (d : J → P),
      (∀ j l, region F (p j l) ⊆ region F (d j)) →
      (∀ j y, y ∈ region F (d j) → ∃ u ∈ W, ∃ f : Vectors K 20,
        (∀ v i, ‖f v i‖ ≤ H * height K (Real.log Z/24)) ∧
        y = vectorCoords (action actFour g (action actFour u f))) →
      (∀ y : Fin 20 → K, ∀ j, embedding y ∈ region F (d j) →
        ∃ l : Pair K, invFour y 0 = l.val.1 ∧ invFour y 1 = l.val.2) →
      (∀ i, ∀ y : Fin 20 → K, y ∈ MulAction.orbit (GroupFour K) (x i) →
        weightOf (r i) (embed y) g W = ∑ j, if embedding y ∈ region F (d j) then ENNReal.ofReal (a j) else 0) →
      (∀ i, ∀ y : Fin 20 → K, y ∈ MulAction.orbit (GroupFour K) (x i) →
        ∀ z : AdelicVectors K 20, (∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) →
        ∀ j, embedding y ∈ region F (d j) →
        embedding y ∈ region F (p j (labels quadricDeltaStarData k z (S ∪ quadricDeltaStarData.activePrimes S z)))) →
      ∀ M : ℝ, 0 ≤ M → windowIntegral S a k F quadricDeltaStarData
        (fun v => localFour v (chosenContent c)) p = μ.toReal * M →
      (∀ j z, embedding z.val ∈ region F (d j) → z ∈ T) ∧
      (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFour x r W i q g) ≠ ⊤ ∧
      |(∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFour x r W i q g).toReal - μ.toReal * M| ≤
        μ.toReal * (C * Z^s) + badCount (R:=GroupFour K) quadricDeltaStarData S k t
          (fun v => localFour v (chosenContent c)) a (fun j l => region F (p j l)) (fun j => region F (d j)) (Z^b) x T := by
  obtain ⟨t,L,ht,h,hi,hvol⟩ := latticeFour q
  have hL : ∀ y : Fin 20 → K,
      (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ y))) ↔
      (fun i => mixedEmbedding K (y i)) ∈ lattice L := fun y =>
    (global_integral t (fun v z => beta q v • z) h y).symm.trans (hi y)
  obtain ⟨R,hR,hbox⟩ := real_box_four (D q).B
    (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i)) W hw H hH
  obtain ⟨C,hC',hcore⟩ := active_core quadricDeltaStarData S k t
    (fun v => localFour v (chosenContent c)) F hBW ht L hL hvol R hR (by decide) (by decide)
    (by decide) hF (fun v y => placeWeight_range _ _ _ _ _ _) hk hp b ε s hs a ha μ hμ hμ' empty hEmpty
  refine ⟨t,C,hC',h,fun Z hZ => ?_⟩
  obtain ⟨T,hT⟩ := candidate_box t L hL _ (mul_nonneg (zero_le_one.trans hR)
    (Real.rpow_nonneg (zero_le_one.trans hZ) (boxExponent 24 (Module.finrank ℚ K) ε)))
  refine ⟨T,fun X x r g hg hx hsol hd hr p d hA hB hreg hu hψ M hM₀ hM => ?_⟩
  have hR' := hbox Z ε hZ hs.eps_pos.le g hg
  have hb' (j : J) (y : Index 20 K → ℝ) (hy : y ∈ region F (d j)) :
      ∀ i, |y i| ≤ R * Z^(boxExponent 24 (Module.finrank ℚ K) ε) := by
    obtain ⟨u,hu',f,hf,rfl⟩ := hB j y hy
    exact hR' u hu' f hf
  have ht' (z : GlobalTwistedVectors (twist t)) (j : J) (hj : embedding z.val ∈ region F (d j)) : z ∈ T :=
    (hT z).mpr (hb' j _ hj)
  let A := fun j l => region F (p j l)
  let B := fun j => region F (d j)
  have hsum (T' : Finset (GlobalTwistedVectors (twist t)))
      (hs' : ∀ z j, embedding z.val ∈ B j → z ∈ T') :=
    weighted_transfer_exact (R:=GroupFour K) quadricDeltaStarData S k t
        (fun v => localFour v (chosenContent c)) a A B W g (integralFour q)
        (global_integral t (fun v y => beta q v • y) h) T' hs' x r (fun i => localWeight (x i))
        hd ha (fun v y => placeWeight_range _ _ _ _ _ _) hA (fun i z => hu i z.val)
        (fun i z hz => hψ i z.val hz (globalRecord t z) (fun v => (global_cast t z v).trans (h v _).symm))
        (fun i => retained_active_four hC U c S b X Z hS hcontent q t h hLow i (x i) (hx i) (hsol i))
  refine ⟨fun j z => ht' z j,(hsum T ht').trans_ne ENNReal.ofReal_ne_top,hcore Z hZ p d hA hb' (fun z j hj => ?_) M hM₀ hM _
    _ (bad_count_nonneg _ _ _ _ _ _ _ _ ha _ _ _) ?_⟩
  · obtain ⟨l,hl⟩ := hreg z.val j hj
    exact regular_record_four q t h z l hl
  · intro T' hT'
    have hs' (z : GlobalTwistedVectors (twist t)) (j : J) (hj : embedding z.val ∈ region F (d j)) : z ∈ T' :=
      hT' z (hb' j _ hj)
    let A := fun j l => region F (p j l)
    let B := fun j => region F (d j)
    refine ⟨missedWeight (R:=GroupFour K) quadricDeltaStarData S k t
      (fun v => localFour v (chosenContent c)) a A x T',
      missed_nonneg _ _ _ _ _ _ _ ha (fun v y => placeWeight_range _ _ _ _ _ _) _ _,?_,?_⟩
    · exact (missed_bound _ _ _ _ _ _ _ _ ha (fun v y => placeWeight_range _ _ _ _ _ _) hA _ _ _).trans_eq
        (bad_count_eq _ _ _ _ _ _ _ _ _ _ _ _ hs' ht')
    · exact hsum T' hs'

end Four
end SelmerRank.HigherRecord
