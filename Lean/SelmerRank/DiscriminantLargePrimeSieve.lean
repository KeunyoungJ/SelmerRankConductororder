import SelmerRank.DiscriminantLargePrimeFiber

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField NumberField.mixedEmbedding
open scoped Classical NumberField BigOperators

namespace SelmerRank

theorem mvPolynomial_zero_grid_count {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 0<n) (P : MvPolynomial (Fin n) R) (hP : P≠0) (S : Finset R) (hs : S.Nonempty) :
    ((Fintype.piFinset fun _ : Fin n=>S).filter fun x=>MvPolynomial.eval x P=0).card≤
      P.totalDegree*S.card^(n-1) := by
  let T := (Fintype.piFinset fun _ : Fin n=>S).filter fun x=>MvPolynomial.eval x P=0
  let q := S.card
  have hq : (0:ℚ≥0)<q := by exact_mod_cast Finset.card_pos.mpr hs
  have hh := MvPolynomial.schwartz_zippel_totalDegree hP S
  change (T.card:ℚ≥0)/q^n≤P.totalDegree/(q:ℚ≥0) at hh
  have he := (div_le_iff₀ (pow_pos hq n)).mp hh
  have hpow : (q:ℚ≥0)^n=(q:ℚ≥0)*(q:ℚ≥0)^(n-1) := by
    rw [← pow_succ',show n-1+1=n by omega]
  rw [hpow,← mul_assoc,div_mul_cancel₀ _ hq.ne'] at he
  exact_mod_cast he

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

def shearSize : ℝ :=
  1+∑ i : Fin n,‖integerArchEmbedding K (D.directionAt (𝓞 K) i.succ)‖

theorem shearSize_one_le : 1≤D.shearSize (K:=K) :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>norm_nonneg _)

theorem transverse_archBound (B : ℝ) (hB : 0≤B) (x : Fin (n+1)→𝓞 K)
    (hx : ∀ i,x i∈integralArchBox B) (i : Fin n) :
    D.transverse x i∈integralArchBox (D.shearSize (K:=K)*B) := by
  change ‖integerArchEmbedding K (x i.succ-D.directionAt (𝓞 K) i.succ*x 0)‖≤_
  rw [map_sub,map_mul]
  have hh : ‖integerArchEmbedding K (D.directionAt (𝓞 K) i.succ)‖≤D.shearSize (K:=K)-1 := by
    unfold shearSize
    rw [add_sub_cancel_left]
    exact Finset.single_le_sum (f:=fun j : Fin n=>‖integerArchEmbedding K (D.directionAt (𝓞 K) j.succ)‖)
      (fun j _=>norm_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ ‖integerArchEmbedding K (x i.succ)‖+
      ‖integerArchEmbedding K (D.directionAt (𝓞 K) i.succ)*integerArchEmbedding K (x 0)‖ :=
      norm_sub_le _ _
    _ ≤ B+‖integerArchEmbedding K (D.directionAt (𝓞 K) i.succ)‖*B :=
      add_le_add (hx i.succ) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hx 0) (norm_nonneg _)))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hh hB]

def largePrimeSingularBox (B M : ℝ) : Set (Fin (n+1)→𝓞 K) :=
  {x | (∀ i,x i∈integralArchBox B) ∧ ∃ v : FinitePrime K, v∉D.exceptionalPlaces K ∧ M<primeNorm v ∧
    D.singular (fun i=>residueMap v (x i))}

theorem largePrimeSingularBox_finite (B M : ℝ) (hB : 0≤B) :
    (D.largePrimeSingularBox (K:=K) B M).Finite := by
  let S := integralArchBoxFinset (K:=K) B hB
  apply (Fintype.piFinset (fun _ : Fin (n+1)=>S)).finite_toSet.subset
  intro x hx
  exact Fintype.mem_piFinset.mpr fun i=>(integralArchBoxFinset_mem B hB (x i)).mpr (hx.1 i)

/-- Cover the actual integral vectors by transverse coordinate fibers.
At zero resultant the whole first-coordinate box is used. The other
fibers are covered through the finite prime support of their resultant. -/
theorem largePrimeSingularBox_explicit (hn : 0<n) (he : 0<e) (B M : ℝ) (hB : 1≤B) (hM : 1<M) :
    let X := D.shearSize (K:=K)*B
    let S := integralArchBoxFinset (K:=K) B (zero_le_one.trans hB)
    let T := integralArchBoxFinset (K:=K) X (zero_le_one.trans (one_le_mul_of_one_le_of_one_le D.shearSize_one_le hB))
    ((D.largePrimeSingularBox (K:=K) B M).ncard:ℝ)≤
      (D.resultantPolynomial.totalDegree:ℝ)*(T.card:ℝ)^(n-1)*S.card+
        (T.card:ℝ)^n*
          (Real.log ((integralPolynomialArchConstant (K:=K) D.resultantPolynomial*X^D.resultantPolynomial.totalDegree)^
            Module.finrank ℚ K)/Real.log M)*
          ((e:ℝ)*(3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/M+1)) := by
  dsimp only
  let X := D.shearSize (K:=K)*B
  have hX : 1≤X := one_le_mul_of_one_le_of_one_le D.shearSize_one_le hB
  let S := integralArchBoxFinset (K:=K) B (zero_le_one.trans hB)
  let T := integralArchBoxFinset (K:=K) X (zero_le_one.trans hX)
  let Y := Fintype.piFinset (fun _ : Fin n=>T)
  let Y₀ := Y.filter fun y=>D.integralResultant y=0
  let Y₁ := Y.filter fun y=>D.integralResultant y≠0
  let cover := Y.biUnion fun y=>(D.largePrimeFiber y S M).image (fun t=>D.lineCoordinates t y)
  have hsub : D.largePrimeSingularBox (K:=K) B M⊆(cover:Set _) := by
    intro x hx
    let y := D.transverse x
    have ht : x 0∈S := (integralArchBoxFinset_mem _ _ _).mpr (hx.1 0)
    have hy : y∈Y := Fintype.mem_piFinset.mpr fun i=>
      (integralArchBoxFinset_mem _ _ _).mpr (D.transverse_archBound B (zero_le_one.trans hB) x hx.1 i)
    have hxy : D.lineCoordinates (x 0) y=x := (D.transverse_decomposition x).symm
    apply Finset.mem_biUnion.mpr
    refine ⟨y,hy,Finset.mem_image.mpr ⟨x 0,?_,hxy⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨ht,?_⟩
    rw [hxy]
    exact hx.2
  have hsum : ((D.largePrimeSingularBox (K:=K) B M).ncard:ℝ)≤
      ∑ y∈Y,((D.largePrimeFiber y S M).card:ℝ) := by
    have hcard : (D.largePrimeSingularBox (K:=K) B M).ncard≤cover.card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub cover.finite_toSet
    refine (by exact_mod_cast hcard : (_:ℝ)≤(cover.card:ℝ)).trans ?_
    have hcover := Finset.card_biUnion_le (s:=Y) (t:=fun y=>(D.largePrimeFiber y S M).image (fun t=>D.lineCoordinates t y))
    exact (by exact_mod_cast hcover : (cover.card:ℝ)≤∑ y∈Y,(((D.largePrimeFiber y S M).image (fun t=>D.lineCoordinates t y)).card:ℝ)).trans
      (Finset.sum_le_sum fun y _=>by exact_mod_cast Finset.card_image_le)
  have hY : Y=Y₀∪Y₁ := by ext y; simp [Y₀,Y₁]; tauto
  have hd : Disjoint Y₀ Y₁ := Finset.disjoint_left.mpr fun y h0 h1=>
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hnz : D.resultantPolynomial≠0 := by
    intro hz
    apply D.resultant_ne_zero'
    rw [← D.resultantPolynomial_witness,hz,map_zero]
  have hP : MvPolynomial.map (Int.castRingHom (𝓞 K)) D.resultantPolynomial≠0 := by
    intro hz
    apply hnz
    apply (MvPolynomial.map_injective (Int.castRingHom (𝓞 K)) Int.cast_injective)
    rwa [map_zero]
  have hY₀ : Y₀.card≤D.resultantPolynomial.totalDegree*T.card^(n-1) := by
    have hh := mvPolynomial_zero_grid_count hn _ hP T (integralArchBoxFinset_nonempty X (zero_le_one.trans hX))
    have hs : (MvPolynomial.map (Int.castRingHom (𝓞 K)) D.resultantPolynomial).totalDegree≤D.resultantPolynomial.totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    have hh' : Y₀=((Fintype.piFinset fun _ : Fin n=>T).filter fun y=>
        MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom (𝓞 K)) D.resultantPolynomial)=0) := by
      unfold Y₀ Y integralResultant
      simp_rw [MvPolynomial.eval_map]
    rw [hh']
    exact hh.trans (Nat.mul_le_mul_right _ hs)
  have hY₁ : Y₁.card≤T.card^n := by
    have hh : Y.card=T.card^n := by simp [Y,Fintype.card_piFinset]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hh
  let C := (Real.log ((integralPolynomialArchConstant (K:=K) D.resultantPolynomial*X^D.resultantPolynomial.totalDegree)^
        Module.finrank ℚ K)/Real.log M)*
      ((e:ℝ)*(3:ℝ)^Module.finrank ℚ K*(B^Module.finrank ℚ K/M+1))
  have hC : 0≤C := by
    have hc : 1 ≤ integralPolynomialArchConstant (K:=K) D.resultantPolynomial*X^D.resultantPolynomial.totalDegree :=
      one_le_mul_of_one_le_of_one_le (integralPolynomialArchConstant_one_le (K:=K) D.resultantPolynomial) (one_le_pow₀ hX)
    dsimp [C]
    exact mul_nonneg (div_nonneg (Real.log_nonneg (one_le_pow₀ hc)) (Real.log_pos hM).le) (by positivity)
  refine hsum.trans ?_
  rw [hY,Finset.sum_union hd]
  calc
    _ ≤ (∑ _y∈Y₀,(S.card:ℝ))+(∑ _y∈Y₁,C) := by
      apply add_le_add
      · exact Finset.sum_le_sum fun y _=>by exact_mod_cast Finset.card_filter_le _ _
      · apply Finset.sum_le_sum
        intro y hy
        exact D.largePrimeFiber_card he y (Finset.mem_filter.mp hy).2 S B X M
          (zero_le_one.trans hB) hX hM
          (fun i=>(integralArchBoxFinset_mem X _ _).mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 i))
          (fun t ht=>(integralArchBoxFinset_mem B _ t).mp ht)
    _ = (Y₀.card:ℝ)*S.card+(Y₁.card:ℝ)*C := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (D.resultantPolynomial.totalDegree:ℝ)*(T.card:ℝ)^(n-1)*S.card+(T.card:ℝ)^n*C := by
      have h₀ : (Y₀.card:ℝ)≤(D.resultantPolynomial.totalDegree:ℝ)*(T.card:ℝ)^(n-1) := by
        exact_mod_cast hY₀
      have h₁ : (Y₁.card:ℝ)≤(T.card:ℝ)^n := by exact_mod_cast hY₁
      exact add_le_add (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right h₁ hC)
    _ = _ := by dsimp [C]; ring

end HomogeneousDiscriminant
end SelmerRank
