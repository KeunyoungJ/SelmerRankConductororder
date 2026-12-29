import SelmerRank.HigherGraphPrincipal
import SelmerRank.HigherBlowupIncidence

/-! The local first blowup chart and the residual diagonal ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ} {R : Type} [CommRing R]

def coordinateIdeal (x : Fin n → R) := Ideal.span (Set.range x)

def affineDiagonal (x : Fin n → R) :=
  Ideal.span (Set.range fun ij : Fin n × Fin n => x ij.1 - x ij.2)

theorem affine_diagonal_span (x : Fin n → R) (i : Fin n) :
    affineDiagonal x = coordinateIdeal (fun a => x a - x i) := by
  apply le_antisymm
  · rw [affineDiagonal,Ideal.span_le,Set.range_subset_iff]
    intro j
    rw [show x j.1 - x j.2 = (x j.1 - x i) - (x j.2 - x i) by ring]
    exact sub_mem (Ideal.subset_span ⟨j.1,rfl⟩) (Ideal.subset_span ⟨j.2,rfl⟩)
  · rw [coordinateIdeal,Ideal.span_le,Set.range_subset_iff]
    exact fun a => Ideal.subset_span ⟨(a,i),rfl⟩

theorem coordinate_principal (x : Fin n → R) (i : Fin n) (h : ∀ a, x i ∣ x a) :
    coordinateIdeal x = Ideal.span {x i} := by
  apply le_antisymm
  · rw [coordinateIdeal,Ideal.span_le,Set.range_subset_iff]
    exact fun a => Ideal.mem_span_singleton.mpr (h a)
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.subset_span (Set.mem_range_self i)


theorem first_ideal_product (x w u : Fin n → R) (i : Fin n) (h : firstIncidence i x w u) :
    let t := fun a => u a - w a
    affineDiagonal x = coordinateIdeal x * coordinateIdeal (fun a => x a - 1) * coordinateIdeal t := by
  intro t
  have h0 : coordinateIdeal x = Ideal.span {x i} :=
    coordinate_principal x i (fun a => ⟨w a,(h.2.2 a).1⟩)
  have h1 : coordinateIdeal (fun a => x a - 1) = Ideal.span {x i - 1} :=
    coordinate_principal _ i (fun a => ⟨u a,(h.2.2 a).2⟩)
  rw [h0,h1,Ideal.span_singleton_mul_span_singleton,affine_diagonal_span x i,coordinateIdeal,
    coordinateIdeal,Ideal.span_mul_span]
  congr 1
  ext a
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨x i * (x i - 1),rfl,t j,Set.mem_range_self j,?_⟩
    have e := h.2.2 j
    unfold t
    linear_combination (x i - 1) * e.1 - x i * e.2
  · rintro ⟨_,rfl,_,⟨j,rfl⟩,rfl⟩
    refine ⟨j,?_⟩
    have e := h.2.2 j
    unfold t
    linear_combination x i * e.2 - (x i - 1) * e.1


theorem first_common_pivot [IsDomain R] [IsLocalRing R] (x : Fin n → R)
    (h0 : ∃ g, g ≠ 0 ∧ coordinateIdeal x = Ideal.span {g})
    (h1 : ∃ g, g ≠ 0 ∧ coordinateIdeal (fun a => x a - 1) = Ideal.span {g})
    (hd : affineDiagonal x ≠ ⊤) :
    ∃ i, x i ≠ 0 ∧ x i - 1 ≠ 0 ∧ (∀ a, x i ∣ x a) ∧ ∀ a, x i - 1 ∣ x a - 1 := by
  obtain ⟨g,hg,he⟩ := h0
  obtain ⟨r,hr,he'⟩ := h1
  obtain ⟨i,hi,hp⟩ := principal_pivot x g hg he
  obtain ⟨j,hj,hq⟩ := principal_pivot (fun a => x a - 1) r hr he'
  have hm (a b : Fin n) : ¬ IsUnit (x a - x b) := by
    intro hu
    apply hd
    exact Ideal.eq_top_of_isUnit_mem (affineDiagonal x) (Ideal.subset_span ⟨(a,b),rfl⟩) hu
  by_cases hu : IsUnit (x i - 1)
  · exact ⟨i,hi,hu.ne_zero,hp,fun _ => hu.dvd⟩
  have hy : IsUnit (x j) := by
    have ht : IsUnit (x i) := by
      apply (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a:=x i) (b:=1-x i)
        (by rw [add_sub_cancel]; exact isUnit_one)).resolve_right
      rw [←neg_sub]
      exact fun h => hu ((IsUnit.neg_iff _).mp h)
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a:=x j) (b:=x i-x j)
      (by rw [add_sub_cancel]; exact ht)).resolve_right (hm i j)
  exact ⟨j,hy.ne_zero,hj,fun _ => hy.dvd,hq⟩


theorem first_incidence_of_principal [IsDomain R] [IsLocalRing R] (x : Fin n → R)
    (h0 : ∃ g, g ≠ 0 ∧ coordinateIdeal x = Ideal.span {g})
    (h1 : ∃ g, g ≠ 0 ∧ coordinateIdeal (fun a => x a - 1) = Ideal.span {g})
    (hd : affineDiagonal x ≠ ⊤) :
    ∃ (i : Fin n) (w u : Fin n → R), x i * (x i - 1) ≠ 0 ∧ firstIncidence i x w u := by
  obtain ⟨i,hi,hj,hw,hu⟩ := first_common_pivot x h0 h1 hd
  choose w hw using hw
  choose u hu using hu
  refine ⟨i,w,u,mul_ne_zero hi hj,?_,?_,fun a => ⟨hw a,hu a⟩⟩
  · exact mul_left_cancel₀ hi ((hw i).symm.trans (mul_one _).symm)
  · exact mul_left_cancel₀ hj ((hu i).symm.trans (mul_one _).symm)

def universalFirst (i : Fin n) (a : Fin n) : MvPolynomial (Fin n) ℚ :=
  X i * (1 + (X i - 1) * firstChart i X a)

theorem universal_first_incidence (i : Fin n) :
    firstIncidence i (universalFirst i) (fun a => 1 + (X i - 1) * firstChart i X a)
      (fun a => 1 + X i * firstChart i X a) := by
  apply (first_chart_iff _ _ _ _).mpr
  refine ⟨firstChart i X,by simp [firstChart],?_⟩
  intro a
  simp [universalFirst,firstChart]


theorem universal_first_ideals (i : Fin n) :
    coordinateIdeal (universalFirst i) = Ideal.span {X i} ∧
    coordinateIdeal (fun a => universalFirst i a - 1) = Ideal.span {X i - 1} ∧
    affineDiagonal (universalFirst i) = Ideal.span {firstFactor ℚ i} * firstIdeal ℚ i := by
  have h := universal_first_incidence i
  have e : universalFirst i i = X i := by simp [universalFirst,firstChart]
  have h0 := coordinate_principal (universalFirst i) i (fun a => ⟨_,(h.2.2 a).1⟩)
  have h1 := coordinate_principal (fun a => universalFirst i a - 1) i (fun a => ⟨_,(h.2.2 a).2⟩)
  rw [e] at h0
  simp only [e] at h1
  refine ⟨h0,h1,?_⟩
  rw [first_ideal_product _ _ _ _ h,h0,h1,Ideal.span_singleton_mul_span_singleton]
  have he : (fun a => 1 + (X i : MvPolynomial (Fin n) ℚ) * firstChart i X a - (1 + (X i - 1) * firstChart i X a)) =
      firstChart i X := by
    funext a
    ring
  rw [he]
  rfl

theorem universal_first_projection (i a : Fin n) :
    firstProjection ℚ i (universalFirst i a) = X i := by
  by_cases h : a = i
  · simp [universalFirst,firstChart,firstProjection,h]
  · simp [universalFirst,firstChart,firstProjection,h]

theorem universal_first_specialize [Algebra ℚ R] (x w u : Fin n → R) (i : Fin n)
    (h : firstIncidence i x w u) :
    ∃ φ : MvPolynomial (Fin n) ℚ →+* R, (∀ a, φ (universalFirst i a) = x a) ∧
      (firstIdeal ℚ i).map φ = coordinateIdeal (fun a => u a - w a) := by
  let v : Fin n → R := fun a => if a = i then x i else u a - w a
  let φ := (aeval (R := ℚ) v).toRingHom
  have he (a : Fin n) : φ (firstChart i X a) = u a - w a := by
    by_cases ha : a = i
    · simp [firstChart,ha,h.1,h.2.1]
    · simp [firstChart,ha,φ,v]
  refine ⟨φ,fun a => ?_,?_⟩
  · rw [universalFirst,map_mul,map_add,map_one,map_mul,map_sub,map_one,he]
    have h' := h.2.2 a
    have hx : φ (X i) = x i := by simp [φ,v]
    rw [hx]
    linear_combination (x i - 1) * h'.1 - x i * h'.2
  · rw [firstIdeal,coordinateIdeal,Ideal.map_span,←Set.range_comp]
    exact congrArg Ideal.span (congrArg Set.range (funext he))

end SelmerRank.HigherRecord
