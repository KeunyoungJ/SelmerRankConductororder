import SelmerRank.RepresentationTorusStability
import SelmerRank.PfaffianSelectedRecordPrecision

/-! Weights of the actual signed Pfaffians and differential quadrics
in the 15 by 15 discriminant determinant. The two diagonal factors
are in span, congruence order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.PfaffianTorus

abbrev Exponents := Fin 5 → ℤ

structure Compatible (x : Fin 50 → ℚ) (a b : Exponents) : Prop where
  first : ∑ i, a i = 0
  second : ∑ i, b i = 0
  entry : ∀ r i j, pfaffianCoordinateMatrices x r i j ≠ 0 → a r + b i + b j = 0

variable {x : Fin 50 → ℚ} {a b : Exponents}

theorem four (b : Exponents) (i : Fin 5) :
    b (i.succAbove 0) + b (i.succAbove 1) + b (i.succAbove 2) +
      b (i.succAbove 3) + b i = ∑ j, b j := by
  rw [Fin.sum_univ_five]
  fin_cases i <;> simp [Fin.succAbove] <;> ring

theorem complement (a : Exponents) (i : Fin 10) :
    let q := pfaffianIndexPair i
    let t := pfaffianOmegaComplement i
    a t.1 + a t.2.1 + a t.2.2.1 + (a q.1 + a q.2) = ∑ j, a j := by
  rw [Fin.sum_univ_five]
  fin_cases i <;> simp [pfaffianIndexPair,pfaffianOmegaComplement] <;> ring

theorem signed (h : Compatible x a b) (i r s : Fin 5)
    (hn : pfaffianOrderedCoefficient x i r s ≠ 0) :
    a r + a s = b i := by
  let u := i.succAbove 0
  let v := i.succAbove 1
  let w := i.succAbove 2
  let z := i.succAbove 3
  have he : b u + b v + b w + b z + b i = 0 := (four b i).trans h.second
  let M := pfaffianCoordinateMatrices x r
  let N := pfaffianCoordinateMatrices x s
  change (-1:ℚ)^i.val * (M u v * N w z - M u w * N v z + M u z * N v w) ≠ 0 at hn
  by_contra hne
  have h₁ : M u v * N w z = 0 := by
    by_contra ht
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
    have hfirst := h.entry r u v h₁
    have hsecond := h.entry s w z h₂
    omega
  have h₂ : M u w * N v z = 0 := by
    by_contra ht
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
    have hfirst := h.entry r u w h₁
    have hsecond := h.entry s v z h₂
    omega
  have h₃ : M u z * N v w = 0 := by
    by_contra ht
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
    have hfirst := h.entry r u z h₁
    have hsecond := h.entry s v w h₂
    omega
  exact hn (by rw [h₁,h₂,h₃,sub_zero,add_zero,mul_zero])

theorem derivative (h : Compatible x a b) (i k r : Fin 5)
    (hn : pfaffianDerivativeCoefficient x i k r ≠ 0) :
    a k + a r = b i := by
  by_contra he
  apply hn
  rw [pfaffianDerivativeCoefficient,show pfaffianOrderedCoefficient x i k r = 0 from
    not_ne_iff.mp fun hn => he (signed h i k r hn),show pfaffianOrderedCoefficient x i r k = 0 from
    not_ne_iff.mp fun hn => he ((add_comm _ _).trans (signed h i r k hn)),add_zero]

theorem differential (h : Compatible x a b) (d : Fin 10) (r s : Fin 5)
    (hn : pfaffianOmegaOrderedCoefficient x d r s ≠ 0) :
    a r + a s = a (pfaffianIndexPair d).1 + a (pfaffianIndexPair d).2 := by
  let c := pfaffianOmegaComplement d
  have he := (complement a d).trans h.first
  by_contra he'
  apply hn
  unfold pfaffianOmegaOrderedCoefficient
  rw [mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_contra hh
  obtain ⟨hh,h₃⟩ := mul_ne_zero_iff.mp hh
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
  have h₄ := derivative h i c.1 r h₁
  have h₅ := h.entry c.2.1 i j h₂
  have h₆ := derivative h j c.2.2.1 s h₃
  change a c.1 + a c.2.1 + a c.2.2.1 + (a (pfaffianIndexPair d).1 + a (pfaffianIndexPair d).2) = 0 at he
  omega

def columns (a : Exponents) (j : Fin 15) : ℤ :=
  a (pfaffianQuadraticMonomial j).1 + a (pfaffianQuadraticMonomial j).2

def rows (a b : Exponents) (i : Fin 15) : ℤ :=
  if h : i.val < 5 then b ⟨i.val,h⟩
  else a (pfaffianIndexPair ⟨i.val-5,by omega⟩).1 +
    a (pfaffianIndexPair ⟨i.val-5,by omega⟩).2

theorem quadratic {F : Fin 5 → Fin 5 → ℚ} {w : ℤ} (h : ∀ i j, F i j ≠ 0 → a i + a j = w)
    (j : Fin 15) (hn : orderedQuadraticCoeff F j ≠ 0) : columns a j = w := by
  let p := pfaffianQuadraticMonomial j
  by_contra he
  have h₁ : F p.1 p.2 = 0 := not_ne_iff.mp (fun h' => he (h _ _ h'))
  have h₂ : F p.2 p.1 = 0 := not_ne_iff.mp (fun h' => he ((add_comm _ _).trans (h _ _ h')))
  change F p.1 p.2 + (if p.1 = p.2 then 0 else F p.2 p.1) ≠ 0 at hn
  exact hn (by rw [h₁,h₂,ite_self,add_zero])

theorem weight_eq (h : Compatible x a b) (i j : Fin 15)
    (hn : pfaffianDiscriminantMatrix x i j ≠ 0) :
    columns a j = rows a b i := by
  rw [rows]
  rw [pfaffianDiscriminantMatrix] at hn
  split_ifs at hn ⊢ with hi
  · exact quadratic (signed h _) j hn
  · exact quadratic (differential h _) j hn

theorem permutation (h : Compatible x a b) (hd : pfaffianDiscriminant x ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 15), ∀ j, columns a j = rows a b (σ j) := by
  rw [pfaffianDiscriminant,det_apply'] at hd
  by_contra! he
  apply hd
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨j,hj⟩ := he σ
  have hm : pfaffianDiscriminantMatrix x (σ j) j = 0 :=
    not_ne_iff.mp (fun h' => hj (weight_eq h _ _ h'))
  rw [Finset.prod_eq_zero (f:=fun i => pfaffianDiscriminantMatrix x (σ i) i) (Finset.mem_univ j) hm,mul_zero]

def parity (z : ℤ) : ℕ := if 2 ∣ z then 0 else 1

theorem parity_difference (a b : Exponents) :
    (∑ i, parity (rows a b i)) = (∑ i, parity (columns a i)) + ∑ i, parity (b i) := by
  have hz (n : ℤ) : parity (n+n) = 0 := by
    rw [parity,ite_eq_left (show 2 ∣ n+n from ⟨n,by ring⟩)]
  simp [Fin.sum_univ_succ,rows,columns,pfaffianQuadraticMonomial,pfaffianIndexPair,hz]
  ring

theorem even_second (h : Compatible x a b) (hd : pfaffianDiscriminant x ≠ 0) (i : Fin 5) :
    2 ∣ b i := by
  obtain ⟨σ,hσ⟩ := permutation h hd
  have hs : (∑ j, parity (columns a j)) = ∑ j, parity (rows a b j) := by
    rw [← Equiv.sum_comp σ (fun j => parity (rows a b j))]
    exact Finset.sum_congr rfl (fun j _ => congrArg parity (hσ j))
  rw [parity_difference] at hs
  have hz : (∑ j, parity (b j)) = 0 := by omega
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (parity (b j)))).mp hz i
    (Finset.mem_univ i)
  simpa [parity] using he

theorem row_nonzero (hd : pfaffianDiscriminant x ≠ 0) (r : Fin 5) :
    ∃ i j, pfaffianCoordinateMatrices x r i j ≠ 0 := by
  by_contra! h
  have he (i : Fin 5) (s : Fin 5) :
      pfaffianOrderedCoefficient x i r s = 0 ∧ pfaffianOrderedCoefficient x i s r = 0 := by
    simp [pfaffianOrderedCoefficient,h]
  have hf (i k : Fin 5) : pfaffianDerivativeCoefficient x i k r = 0 := by
    rw [pfaffianDerivativeCoefficient,(he i k).2,(he i k).1,add_zero]
  have hc : ∃ j, pfaffianQuadraticMonomial j = (r,r) := by
    fin_cases r
    · exact ⟨0,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨9,rfl⟩
    · exact ⟨12,rfl⟩
    · exact ⟨14,rfl⟩
  obtain ⟨j,hj⟩ := hc
  apply hd
  apply det_eq_zero_of_column_eq_zero j
  intro i
  unfold pfaffianDiscriminantMatrix orderedQuadraticCoeff
  split
  · simp [hj,(he _ _).1]
  · simp [hj,pfaffianOmegaOrderedCoefficient,hf]

theorem even_first (h : Compatible x a b) (hd : pfaffianDiscriminant x ≠ 0) (r : Fin 5) :
    2 ∣ a r := by
  obtain ⟨i,j,hij⟩ := row_nonzero hd r
  have he := h.entry r i j hij
  obtain ⟨s,hs⟩ := even_second h hd i
  obtain ⟨t,ht⟩ := even_second h hd j
  exact ⟨-s-t,by omega⟩

def size (a b : Exponents) := (∑ i, (a i).natAbs) + ∑ i, (b i).natAbs

theorem all_zero (hd : pfaffianDiscriminant x ≠ 0)
    (h : Compatible x a b) : a = 0 ∧ b = 0 := by
  suffices ∀ n : ℕ, ∀ u v, Compatible x u v → size u v ≤ n → u = 0 ∧ v = 0 from
    this (size a b) a b h le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hu hv
    by_cases hn : size u v = 0
    · unfold size at hn
      obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hn
      constructor <;> ext i
      · have h₃ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (u i).natAbs)).mp h₁ i
          (Finset.mem_univ i)
        exact Int.natAbs_eq_zero.mp h₃
      · have h₃ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (v i).natAbs)).mp h₂ i
          (Finset.mem_univ i)
        exact Int.natAbs_eq_zero.mp h₃
    choose p hp using even_first hu hd
    choose q hq using even_second hu hd
    have hs : size u v = 2 * size p q := by
      unfold size
      simp_rw [hp,hq,Int.natAbs_mul,show (2:ℤ).natAbs = 2 from rfl,← Finset.mul_sum,mul_add]
    have ht : Compatible x p q := by
      constructor
      · have he := hu.first
        simp_rw [hp,←Finset.mul_sum] at he
        omega
      · have he := hu.second
        simp_rw [hq,←Finset.mul_sum] at he
        omega
      · intro r i j h
        have he := hu.entry r i j h
        rw [hp,hq,hq] at he
        omega
    obtain ⟨rfl,rfl⟩ := ih (size p q) (by omega) p q ht le_rfl
    exact ⟨funext fun i => by simp [hp],funext fun i => by simp [hq]⟩

theorem rational_unit (q : ℚ) (hq : q ≠ 0)
    (hz : ∀ p : ℕ, p.Prime → padicValRat p q = 0) : q ^ 2 = 1 := by
  have hnum := Rat.num_ne_zero.mpr hq
  have hn : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum
  have hs (p : ℕ) (hp : p.Prime) : p ∣ q.num.natAbs ↔ p ∣ q.den := by
    let : Fact p.Prime := ⟨hp⟩
    have he := hz p hp
    rw [padicValRat_def,padicValInt,sub_eq_zero] at he
    rw [dvd_iff_padicValNat_ne_zero hn,
      dvd_iff_padicValNat_ne_zero q.den_nz]
    exact iff_of_eq (congrArg (· ≠ 0) (by exact_mod_cast he))
  have hno (p : ℕ) (hp : p.Prime) : ¬p ∣ q.num.natAbs :=
    fun h => hp.not_dvd_one (by rw [← q.reduced.gcd_eq_one]; exact Nat.dvd_gcd h ((hs p hp).mp h))
  have h1 : q.num.natAbs = 1 := by
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    exact hno p hp hd
  have h2 : q.den = 1 := by
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    exact hno p hp ((hs p hp).mpr hd)
  rw [← Rat.coe_int_num_of_den_eq_one h2]
  have he : q.num = 1 ∨ q.num = -1 := by omega
  rcases he with he | he <;> norm_num [he]

theorem compatible_entry (a b : Exponents) (q : Fin 50 → ℚ)
    (h : ∀ i, q i ≠ 0 → a (pfaffianTorusIndex i).1 + b (pfaffianTorusIndex i).2.1 +
      b (pfaffianTorusIndex i).2.2 = 0) :
    ∀ r i j, pfaffianCoordinateMatrices q r i j ≠ 0 → a r + b i + b j = 0 := by
  have h' (r : Fin 5) (l : Fin 10) (hl : pfaffianCoordinateEntry q r l ≠ 0) :
      a r + b (pfaffianIndexPair l).1 + b (pfaffianIndexPair l).2 = 0 := by
    let k : Fin 50 := ⟨10*r.val+l.val,by omega⟩
    have hk : pfaffianTorusIndex k = (r,pfaffianIndexPair l) := by
      have h1 : (10*r.val+l.val)/10 = r.val := by omega
      have h2 : (10*r.val+l.val)%10 = l.val := by omega
      have he : (⟨k.val%10,by omega⟩ : Fin 10) = l := Fin.ext h2
      have hf : (⟨k.val/10,by omega⟩ : Fin 5) = r := Fin.ext h1
      unfold pfaffianTorusIndex
      rw [hf,he]
    have he := h k hl
    rw [hk] at he
    exact he
  intro r i j he
  fin_cases i <;> fin_cases j <;> simp [pfaffianCoordinateMatrices] at he
  all_goals
    have h₁ := h' r _ he
    first | exact h₁ | rw [add_assoc, add_comm (b _), ←add_assoc]; exact h₁

theorem finite : PfaffianFiniteDiagonalStabilizerInput := by
  intro x hd
  let S : Set ℚ := {1,-1}
  let : Finite S := ((Set.finite_singleton (-1:ℚ)).insert 1).to_subtype
  let f (p : (Fin 5 → S) × (Fin 5 → S)) := ((fun i => (p.1 i).val),fun j => (p.2 j).val)
  refine (Set.finite_range f).subset ?_
  rintro p ⟨h₁,h₂,h⟩
  have hp (i : Fin 5) : p.1 i ≠ 0 :=
    fun he => one_ne_zero (h₁.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) he))
  have hq (i : Fin 5) : p.2 i ≠ 0 :=
    fun he => one_ne_zero (h₂.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) he))
  have hval (q : ℕ) (hq' : q.Prime) :
      (fun i => padicValRat q (p.1 i)) = 0 ∧ (fun i => padicValRat q (p.2 i)) = 0 := by
    let : Fact q.Prime := ⟨hq'⟩
    have hsum (u : Fin 5 → ℚ) (hu : ∀ i, u i ≠ 0) (he : ∏ i, u i = 1) :
        ∑ i, padicValRat q (u i) = 0 := by
      have h' := congrArg (padicValRat q) he
      rw [Fin.prod_univ_five] at h'
      rw [padicValRat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hu 0) (hu 1)) (hu 2)) (hu 3)) (hu 4),
        padicValRat.mul (mul_ne_zero (mul_ne_zero (hu 0) (hu 1)) (hu 2)) (hu 3),
        padicValRat.mul (mul_ne_zero (hu 0) (hu 1)) (hu 2),padicValRat.mul (hu 0) (hu 1),
        padicValRat.one] at h'
      rw [Fin.sum_univ_five]
      exact h'
    apply all_zero hd
    refine ⟨hsum _ hp h₁,hsum _ hq h₂,compatible_entry _ _ _ ?_⟩
    intro i hi
    let k := pfaffianTorusIndex i
    have he : p.1 k.1 * p.2 k.2.1 * p.2 k.2.2 = 1 :=
      mul_right_cancel₀ hi ((congrFun h i).trans (one_mul (x i)).symm)
    have hf := congrArg (padicValRat q) he
    rw [padicValRat.mul (mul_ne_zero (hp _) (hq _)) (hq _),padicValRat.mul (hp _) (hq _),
      padicValRat.one] at hf
    exact hf
  have hem (t : ℚ) (ht : t ≠ 0) (hv : ∀ q : ℕ, q.Prime → padicValRat q t = 0) : t ∈ S := by
    have hx := sq_eq_sq_iff_eq_or_eq_neg.mp ((rational_unit t ht hv).trans (one_pow _).symm)
    simpa [S] using hx
  exact ⟨(fun i => ⟨p.1 i,hem _ (hp i) (fun q hq' => congrFun (hval q hq').1 i)⟩,
    fun i => ⟨p.2 i,hem _ (hq i) (fun q hq' => congrFun (hval q hq').2 i)⟩),rfl⟩

open NumberField
open scoped NumberField
variable {K : Type} [Field K] [NumberField K]

theorem pfaffianBadCosetProduct_bound_actual
    (hI : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput) :
    ∃ C : ℕ,0<C ∧ ∀ x : Fin 50→𝓞 K,(pfaffianScaledDiscriminantData hD).eval x≠0→
      Finite (∀ v : idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal x),
        admissiblePfaffianCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))) ∧
      (Nat.card (∀ v : idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal x),
        admissiblePfaffianCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))):ℝ)≤
        (((pfaffianScaledDiscriminantData hD).badIdeal x).val.absNorm:ℝ)^C :=
  pfaffianBadCosetProduct_bound finite hI hD

theorem pfaffian_selectedRecord_cosets_actual
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput) :
    ∃ c : ℕ,0<c ∧∀ (S T : Finset (FinitePrime K)) (x y : HomogeneousDiscriminant.AdelicVectors K 50)
      (v : FinitePrime K),
      v∈S∪idealPrimeSupport ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) →
      (pfaffianScaledDiscriminantData hD).eval (x v)≠0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) c v) →
      admissiblePfaffianCosets v (x v)=admissiblePfaffianCosets v (y v) ∧
      smoothAdmissiblePfaffianCosets v hD (x v)=smoothAdmissiblePfaffianCosets v hD (y v) :=
  pfaffian_selectedRecord_cosets finite hInv hD

theorem smoothAdmissiblePfaffianCosets_card_actual (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (30:LocalResidue w)≠0 → (1296:LocalResidue w)≠0 → (46656:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ (a : Fin 50→LocalIntegers w),
      integralPolynomialValue w pfaffianDiscriminantPolynomial a≠0 →
      ∀ {S : Type} [Fintype S]
      (G : S→Matrix (Fin 5) (Fin 5) (LocalField w))
      (H : S→Matrix (Fin 5) (Fin 5) (LocalField w)),
      (∀ s t,s.det*t.det^2=1→pfaffianVectorTransform ((LocalIntegers w).subtype ∘ a) s t=
        (LocalIntegers w).subtype ∘ a→∃ i : S,∃ z z' : LocalField w,
          z≠0 ∧ z'≠0 ∧ s=z • G i ∧ t=z' • H i) →
      Finite (smoothAdmissiblePfaffianCosets w hD a) ∧
      Nat.card (smoothAdmissiblePfaffianCosets w hD a)≤C*Fintype.card S :=
  smoothAdmissiblePfaffianCosets_card finite hInv hD N₀

end SelmerRank.PfaffianTorus
