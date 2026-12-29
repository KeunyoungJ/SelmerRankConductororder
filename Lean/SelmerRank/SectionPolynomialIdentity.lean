import SelmerRank.CubicWeierstrassTangent
import SelmerRank.InvariantFiberGradient
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Polynomial identities on section charts by counting.
Only one regular section point is needed for the square-chart version.
For cubics the existing eight-dimensional lower bound suffices. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank.SectionTest
variable {n : ℕ} {k : Type} [Field k] [Fintype k]

/-- A polynomial of bounded degree cannot vanish on a fixed positive
fraction of a sufficiently large finite vector space. -/
theorem identity_of_card (T : Finset (Fin n → k)) (p : MvPolynomial (Fin n) k) (B : ℕ)
    (hT : Fintype.card k ^ n ≤ B*T.card)
    (hq : B*p.totalDegree < Fintype.card k)
    (hz : ∀ x ∈ T, eval x p = 0) : p = 0 := by
  by_contra hp
  let q := Fintype.card k
  have hq0 : 0 < q := Fintype.card_pos
  have h := schwartz_zippel_totalDegree hp (Finset.univ (α:=k))
  rw [Fintype.piFinset_univ,Finset.card_univ] at h
  let Z := (Finset.univ : Finset (Fin n → k)).filter (fun x => eval x p = 0)
  change (Z.card:ℚ≥0)/(q^n:ℚ≥0) ≤ p.totalDegree/q at h
  have h₁ : Z.card*q ≤ p.totalDegree*q^n := by
    exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast pow_pos hq0 n)
      (by exact_mod_cast hq0)).mp h
  have hTZ : T ⊆ Z := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz x hx⟩
  have h₂ : q^n*q ≤ B*p.totalDegree*q^n := by
    calc
      _ ≤ B*Z.card*q := Nat.mul_le_mul_right q (hT.trans
        (Nat.mul_le_mul_left B (Finset.card_le_card hTZ)))
      _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_assoc]; exact Nat.mul_le_mul_left B h₁
  rw [mul_comm (q^n)] at h₂
  exact (not_lt_of_ge h₂) (Nat.mul_lt_mul_of_pos_right hq (pow_pos hq0 n))

/-- A single nonsingular Jacobian specialization gives polynomial
identity testing for the joint map (t,A,B) ↦ u(t)ι(A,B). -/
theorem square_chart {R : Type} [CommRing R]
    (f : Fin n → MvPolynomial (Fin n) R) (d : ℕ) :
    ∃ N : ℕ, ∀ {l : Type} [Field l] [Fintype l] (φ : R →+* l) (a : Fin n → l),
      N < Fintype.card l →
      (Matrix.of fun i j => eval a (pderiv j (map φ (f i)))).det ≠ 0 →
      ∀ P : MvPolynomial (Fin n) l, P.totalDegree ≤ d →
        (∀ t, eval (fun i => eval t (map φ (f i))) P = 0) → P = 0 := by
  obtain ⟨M,D,h⟩ := regularPolynomialImage_bound f
  refine ⟨max (2*D) (2*M*d),?_⟩
  intro l _ _ φ a hq hj P hd hz
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  refine identity_of_card _ P _ (h φ a h₁ hj) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) h₂) ?_
  intro x hx
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
  exact hz t

omit [Field k] in
theorem packing (f : k × k → (Fin n → k) → (Fin (n+2) → k))
    (I : (Fin (n+2) → k) → k × k)
    (hI : ∀ z t, I (f z t) = z) (B : ℕ)
    (hc : ∀ z, Fintype.card k ^ n ≤ B*(Finset.univ.image (f z)).card) :
    Fintype.card k ^ (n+2) ≤
      B * (Finset.univ.biUnion (fun z => Finset.univ.image (f z))).card := by
  let T := fun z => Finset.univ.image (f z)
  have hd : (↑(Finset.univ : Finset (k × k)) : Set (k × k)).PairwiseDisjoint T := by
    intro z _ w _ hne
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,_,he⟩ := Finset.mem_image.mp hx'
    exact hne ((hI z t).symm.trans (by rw [←he,hI]))
  rw [Finset.card_biUnion hd,Finset.mul_sum]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => hc z)
  simpa [Finset.sum_const,Fintype.card_prod,pow_add,pow_two,mul_comm,mul_assoc] using h

/-- The section ratio R is the same for every component. It is forced
to be constant by one nonzero component with the correct degree.
The relation is needed only on the chosen chart images. -/
theorem constant_ratio {ι : Type} (P Q : ι → MvPolynomial (Fin (n+2)) k)
    (R : MvPolynomial (Fin (n+2)) k)
    (T : Finset (Fin (n+2) → k)) (B : ℕ)
    (hT : Fintype.card k ^ (n+2) ≤ B*T.card)
    (hq : ∀ i, B*(P i - R*Q i).totalDegree < Fintype.card k)
    (he : ∀ i, ∀ x ∈ T, eval x (P i) = eval x R * eval x (Q i))
    (i₀ : ι) (hp : P i₀ ≠ 0) (hd : (P i₀).totalDegree ≤ n)
    (hh : (Q i₀).IsHomogeneous n) :
    ∃ c : k, c ≠ 0 ∧ ∀ i, P i = C c * Q i := by
  have hi (i : ι) : P i = R * Q i := by
    apply sub_eq_zero.mp
    apply identity_of_card T _ B hT (hq i)
    intro x hx
    rw [map_sub,map_mul,he i x hx,sub_self]
  have hr : R ≠ 0 := fun h => hp (by rw [hi,h,zero_mul])
  have hq₀ : Q i₀ ≠ 0 := fun h => hp (by rw [hi,h,mul_zero])
  rw [hi,totalDegree_mul_of_isDomain hr hq₀,hh.totalDegree hq₀] at hd
  have hR := totalDegree_eq_zero_iff_eq_C (p:=R) |>.mp (by omega)
  refine ⟨R.coeff 0,fun h => hr (hR.trans (by rw [h,map_zero])),?_⟩
  intro i
  exact (hi i).trans (congrArg (· * Q i) hR)

omit [Fintype k] in
theorem minor_degree (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n+2)) k))
    (h : ∀ i j, (A i j).totalDegree ≤ 1) : A.det.totalDegree ≤ n := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => h (σ i) i)).trans (by simp)

def cubicTangent (i : Fin 10) (j : Fin 8) : (Fin 10 → k) →ₗ[k] k where
  toFun x := eval 0 (pderiv j (cubicSLChart x i))
  map_add' x y := by
    have he : cubicSLChart (x+y) i = cubicSLChart x i + cubicSLChart y i := by
      have ha : ternaryCubicOfCoeffs (fun j => C ((x+y) j) : Fin 10 → MvPolynomial (Fin 8) k) =
          ternaryCubicOfCoeffs (fun j => C (x j)) + ternaryCubicOfCoeffs (fun j => C (y j)) := by
        simp only [ternaryCubicOfCoeffs,Pi.add_apply,map_add,add_mul]
        abel
      unfold cubicSLChart
      rw [ha,map_add]
      simp
    rw [he,map_add,map_add]
  map_smul' c x := by
    have he : cubicSLChart (c • x) i = C c * cubicSLChart x i := by
      have hs : ternaryCubicOfCoeffs (fun j => C ((c • x) j) : Fin 10 → MvPolynomial (Fin 8) k) =
          C (C c) * ternaryCubicOfCoeffs (fun j => C (x j)) := by
        simp only [ternaryCubicOfCoeffs,Pi.smul_apply,smul_eq_mul,map_mul,mul_add,mul_assoc]
      unfold cubicSLChart
      rw [hs,map_mul,bind₁_C_right,coeff_C_mul]
    rw [he,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,eval_C]
    rfl

def linearEntry {r : ℕ} (l : (Fin r → k) →ₗ[k] k) : MvPolynomial (Fin r) k :=
  ∑ i, C (l (Pi.single i 1)) * X i

omit [Fintype k] in
theorem linearEntry_eval {r : ℕ} (l : (Fin r → k) →ₗ[k] k) (x : Fin r → k) :
    eval x (linearEntry l) = l x := by
  have he : (∑ i, x i • (Pi.single i 1 : Fin r → k)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [linearEntry,map_sum,←congrArg l he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,eval_C,eval_X,map_smul,smul_eq_mul,mul_comm]

omit [Fintype k] in
theorem linearEntry_degree {r : ℕ} (l : (Fin r → k) →ₗ[k] k) :
    (linearEntry l).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

def cubicMinor (J : Fin 8 → Fin 10) : MvPolynomial (Fin 10) k :=
  (Matrix.of fun i j => linearEntry (cubicTangent (J i) j)).det

omit [Fintype k] in
theorem cubicMinor_eval (J : Fin 8 → Fin 10) (x : Fin 10 → k) :
    eval x (cubicMinor J) =
      (Matrix.of fun i j => eval 0 (pderiv j (cubicSLChart x (J i)))).det := by
  rw [cubicMinor,RingHom.map_det]
  congr 1
  ext i j
  exact linearEntry_eval (cubicTangent (J i) j) x

omit [Fintype k] in
theorem cubicMinor_degree (J : Fin 8 → Fin 10) :
    (cubicMinor (k:=k) J).totalDegree ≤ 8 :=
  minor_degree _ (fun i j => linearEntry_degree (cubicTangent (J i) j))



abbrev Rows := {u : Fin 10 × Fin 10 // u.1 ≠ u.2}
def base : Rows := ⟨(5,9),by decide⟩
def chart (z : k × k) (t : Fin 8 → k) (i : Fin 10) : k :=
  eval t (cubicSLChart (cubicWeierstrassCoordinates z.1 z.2) i)

variable {D : HomogeneousDiscriminant 9 12}

def wedge (I : IntegralInvariantDiscriminant D) (s : Rows → k) (u : Rows) :
    MvPolynomial (Fin 10) k :=
  let a := I.A.map (Int.castRingHom k)
  let b := I.B.map (Int.castRingHom k)
  C (s u) * (pderiv u.val.1 a * pderiv u.val.2 b - pderiv u.val.2 a * pderiv u.val.1 b)

omit [Fintype k] in
theorem wedge_degree (I : IntegralInvariantDiscriminant D)
    (hA : I.A.IsHomogeneous 4) (hB : I.B.IsHomogeneous 6) (s : Rows → k) (u : Rows) :
    (wedge I s u).IsHomogeneous 8 := by
  have a := hA.map (Int.castRingHom k)
  have b := hB.map (Int.castRingHom k)
  exact (isHomogeneous_C _ _).mul
    ((a.pderiv.mul b.pderiv).sub (a.pderiv.mul b.pderiv))

omit [Fintype k] in
theorem wedge_eval (I : IntegralInvariantDiscriminant D) (s : Rows → k)
    (u : Rows) (x : Fin 10 → k) :
    eval x (wedge I s u) =
      s u * (I.gradA x u.val.1 * I.gradB x u.val.2 - I.gradA x u.val.2 * I.gradB x u.val.1) := by
  simp only [wedge,map_mul,map_sub,eval_C,IntegralInvariantDiscriminant.gradA,
    IntegralInvariantDiscriminant.gradB]

/-- Test the wedge on the actual SL₃ translates of the section. The ratio
may vary there a priori. The conclusion applies to *every* smooth zero of D
and returns both complementary minors used for the exact lift. -/
theorem cubic_smooth (d : ℕ) :
    ∃ N : ℕ, ∀ {l : Type} [Field l] [Fintype l] (_h₂ : (2:l)≠0) (_h₃ : (3:l)≠0),
      N < Fintype.card l →
      ∀ {Δ : HomogeneousDiscriminant 9 12} (I : IntegralInvariantDiscriminant Δ),
      I.A.IsHomogeneous 4 → I.B.IsHomogeneous 6 →
      ∀ (π : (Fin 10 → l) → l × l), (∀ z t, π (chart z t) = z) →
      ∀ (J : Rows → Fin 8 → Fin 10) (s : Rows → l) (R : MvPolynomial (Fin 10) l),
      J base = cubicWeierstrassProjection →
      (∀ u i, i ≠ u.val.1 → i ≠ u.val.2 → ∃ a, J u a = i) →
      (∀ u, s u ≠ 0) → R.totalDegree ≤ d →
      (∀ u z t, eval (chart z t) (cubicMinor (J u)) =
        eval (chart z t) R * eval (chart z t) (wedge I s u)) →
      ∀ x : Fin 10 → l, Δ.eval x = 0 → ¬Δ.singular x →
      ∃ (i j : Fin 10) (L : Fin 8 → Fin 10), i ≠ j ∧
        (∀ a, a ≠ i → a ≠ j → ∃ b, L b = a) ∧
        I.gradA x i * I.gradB x j - I.gradA x j * I.gradB x i ≠ 0 ∧
        (Matrix.of fun a b => eval 0 (pderiv b (cubicSLChart x (L a)))).det ≠ 0 := by
  obtain ⟨M,D₀,hm⟩ := cubicSLChart_weierstrass_image_bound
  refine ⟨max (2*D₀) (2*M*(d+8)),?_⟩
  intro l _ _ h₂ h₃ hq Δ I hA hB π hπ J s R hJ hc hs hr he x hz hx
  obtain ⟨hq₁,hq₂⟩ := max_lt_iff.mp hq
  let T := Finset.univ.biUnion (fun z : l × l => Finset.univ.image (chart z))
  have hT : Fintype.card l ^ (8+2) ≤ 2*M*T.card :=
    packing chart π hπ (2*M) (fun z => hm z.1 z.2 h₂ h₃ hq₁)
  let P : Rows → MvPolynomial (Fin 10) l := fun u => cubicMinor (J u)
  have hp : P base ≠ 0 := by
    intro h
    have heval : eval (cubicWeierstrassCoordinates (0:l) 0) (P base) = 0 := by rw [h,map_zero]
    unfold P at heval
    rw [hJ,cubicMinor_eval] at heval
    exact cubicSLChart_weierstrass_minor h₂ h₃ 0 0 heval
  have hq' (u : Rows) : 2*M*(P u - R*wedge I s u).totalDegree < Fintype.card l := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ((totalDegree_sub _ _).trans ?_)) hq₂
    exact max_le ((cubicMinor_degree _).trans (by omega))
      ((totalDegree_mul _ _).trans (Nat.add_le_add hr (wedge_degree I hA hB s u).totalDegree_le))
  have hid (u : Rows) (y : Fin 10 → l) (hy : y ∈ T) :
      eval y (P u) = eval y R * eval y (wedge I s u) := by
    obtain ⟨z,_,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact he u z t
  obtain ⟨c,hc₀,heq⟩ := constant_ratio P (wedge I s) R T (2*M) hT hq' hid base hp
    (cubicMinor_degree _) (wedge_degree I hA hB s base)
  obtain ⟨i,j,hij⟩ := I.smoothInvariant_minor 2 (by simpa using h₂) hA hB h₂ h₃ x hz hx
  have hne : i ≠ j := by rintro rfl; exact hij (sub_self _)
  let u : Rows := ⟨(i,j),hne⟩
  refine ⟨i,j,J u,hne,hc u,hij,?_⟩
  rw [←cubicMinor_eval,show cubicMinor (J u) = _ from heq u,map_mul,eval_C,wedge_eval]
  exact mul_ne_zero hc₀ (mul_ne_zero (hs u) hij)

end SelmerRank.SectionTest
