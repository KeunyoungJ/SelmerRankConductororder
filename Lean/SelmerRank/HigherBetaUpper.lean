import SelmerRank.HigherWindowCore

/-! Pointwise upper on a fixed beta lattice. The projection graph
is shared by all labels and all values of the shell parameters. -/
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

def windowIntegral (D : HomogeneousDiscriminant n e)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (p : J → Labels K (n+1) k → P) :=
  (∫ x, localProduct S w x (D.activePrimes S x) *
    (∑ j, a j * volume.real (region F (p j (labels D k x (S ∪ D.activePrimes S x)))))
    ∂vectorLaw K (n+1)) / ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1)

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

include hS ha hBW hk hH hμ hμ' hw hF hs hp in
theorem beta_upper_four :
    ∃ Z₀ C : ℝ, 2 ≤ Z₀ ∧ 0 ≤ C ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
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
        weightOf (r i) (embed y) g W ≤ ∑ j, if embedding y ∈ region F (d j) then ENNReal.ofReal (a j) else 0) →
      (∀ i, ∀ y : Fin 20 → K, y ∈ MulAction.orbit (GroupFour K) (x i) →
        ∀ z : AdelicVectors K 20, (∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) →
        ∀ j, embedding y ∈ region F (d j) →
        embedding y ∈ region F (p j (labels quadricDeltaStarData k z (S ∪ quadricDeltaStarData.activePrimes S z)))) →
      ∀ M : ℝ, windowIntegral S a k F quadricDeltaStarData
        (fun v => localFour v (chosenContent c)) p ≤ μ.toReal * M →
      (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFour x r W i q g) ≤
        μ * ENNReal.ofReal (M + C * Z^s) := by
  obtain ⟨t,L,ht,h,hi,hvol⟩ := latticeFour q
  have hL : ∀ y : Fin 20 → K,
      (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ y))) ↔
      (fun i => mixedEmbedding K (y i)) ∈ lattice L := fun y =>
    (global_integral t (fun v z => beta q v • z) h y).symm.trans (hi y)
  obtain ⟨R,hR,hbox⟩ := real_box_four (D q).B
    (fun i => WeilBeta.arch (QuadricWeilAdeles.δGroup K) ((D q).δ i)) W hw H hH
  obtain ⟨Z₀,hZ₀,hm⟩ := transfer_four a ha hC U c S b hs.positive hS q t h k
  obtain ⟨C,hC',hcore⟩ := window_core quadricDeltaStarData S k t
    (fun v => localFour v (chosenContent c)) F hBW ht L hL hvol R hR (by decide) (by decide)
    (by decide) hF (fun v y => placeWeight_range _ _ _ _ _ _) hk hp b ε s hs a ha μ hμ hμ'
  refine ⟨Z₀,C,hZ₀,hC',fun X Z hz x r g hg hx hsol hd hr p d hA hB hreg hu hψ M hM => ?_⟩
  have hZ : 1 ≤ Z := (by norm_num : (1:ℝ) ≤ 2).trans (hZ₀.trans hz)
  have hR' := hbox Z ε hZ hs.eps_pos.le g hg
  refine hcore Z hZ p d hA (fun j y hy => ?_) (fun z j hj => ?_) M hM _ (fun T hT => ?_)
  · obtain ⟨u,hu',f,hf,rfl⟩ := hB j y hy
    exact hR' u hu' f hf
  · obtain ⟨l,hl⟩ := hreg z.val j hj
    exact regular_record_four q t h z l hl
  · refine hm X Z hz x r H W g T _ _ hx hsol hd hr (fun z hz' => ?_)
      (fun z => hreg z.val) (fun i z => hu i z.val)
      (fun i z he => hψ i z.val he (globalRecord t z) (fun v => (global_cast t z v).trans (h v _).symm))
    obtain ⟨u,hu',f,hf,he⟩ := hz'
    apply hT
    rw [←coords_embed,he]
    exact hR' u hu' f hf

end Four
section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (D : ∀ q : Class K, CoverFive q) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (q : Class K) (F : (P × (Index 50 K → ℝ)) × V → Prop) (hF : RealExpRegion _ F)
    (hs : WindowPowers 50 60 (Module.finrank ℚ K) k b ε s)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K 50) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) → (pfaffianScaledDiscriminantData hD).eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) k v) →
      localFive v hD N₀ (chosenContent c) (x v) = localFive v hD N₀ (chosenContent c) (y v))

include hInv hS ha hBW hk hH hμ hμ' hw hF hs hp in
theorem beta_upper_five :
    ∃ Z₀ C : ℝ, 2 ≤ Z₀ ∧ 0 ≤ C ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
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
        weightOf (r i) (embed y) g W ≤ ∑ j, if embedding y ∈ region F (d j) then ENNReal.ofReal (a j) else 0) →
      (∀ i, ∀ y : Fin 50 → K, y ∈ MulAction.orbit (GroupFive K) (x i) →
        ∀ z : AdelicVectors K 50, (∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) →
        ∀ j, embedding y ∈ region F (d j) →
        embedding y ∈ region F (p j (labels (pfaffianScaledDiscriminantData hD) k z (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S z)))) →
      ∀ M : ℝ, windowIntegral S a k F (pfaffianScaledDiscriminantData hD)
        (fun v => localFive v hD N₀ (chosenContent c)) p ≤ μ.toReal * M →
      (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFive x r W i q g) ≤
        μ * ENNReal.ofReal (M + C * Z^s) := by
  obtain ⟨t,L,ht,h,hi,hvol⟩ := latticeFive q
  have hL : ∀ y : Fin 50 → K,
      (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ y))) ↔
      (fun i => mixedEmbedding K (y i)) ∈ lattice L := fun y =>
    (global_integral t (fun v z => beta q v • z) h y).symm.trans (hi y)
  obtain ⟨R,hR,hbox⟩ := real_box_five (D q).B
    (fun i => WeilBeta.arch (PfaffianWeilAdeles.δGroup K) ((D q).δ i)) W hw H hH
  obtain ⟨Z₀,hZ₀,hm⟩ := transfer_five a ha hC U c S b hs.positive hS hInv hD N₀ q t h k
  obtain ⟨C,hC',hcore⟩ := window_core (pfaffianScaledDiscriminantData hD) S k t
    (fun v => localFive v hD N₀ (chosenContent c)) F hBW ht L hL hvol R hR (by decide) (by decide)
    (by decide) hF (fun v y => placeWeight_range _ _ _ _ _ _) hk hp b ε s hs a ha μ hμ hμ'
  refine ⟨Z₀,C,hZ₀,hC',fun X Z hz x r g hg hx hsol hd hr p d hA hB hreg hu hψ M hM => ?_⟩
  have hZ : 1 ≤ Z := (by norm_num : (1:ℝ) ≤ 2).trans (hZ₀.trans hz)
  have hR' := hbox Z ε hZ hs.eps_pos.le g hg
  refine hcore Z hZ p d hA (fun j y hy => ?_) (fun z j hj => ?_) M hM _ (fun T hT => ?_)
  · obtain ⟨u,hu',f,hf,rfl⟩ := hB j y hy
    exact hR' u hu' f hf
  · obtain ⟨l,hl⟩ := hreg z.val j hj
    exact regular_record_five hInv hD N₀ q t h z l hl
  · refine hm X Z hz x r H W g T _ _ hx hsol hd hr (fun z hz' => ?_)
      (fun z => hreg z.val) (fun i z => hu i z.val)
      (fun i z he => hψ i z.val he (globalRecord t z) (fun v => (global_cast t z v).trans (h v _).symm))
    obtain ⟨u,hu',f,hf,he⟩ := hz'
    apply hT
    rw [←coords_embed,he]
    exact hR' u hu' f hf

end Five
end SelmerRank.HigherRecord
