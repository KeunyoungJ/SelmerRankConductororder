import SelmerRank.HigherDiagonalLog

/-! Principal pullbacks of the four base ideals on all the graph charts. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
variable {n : ℕ}

def directionEntry (i : SchemeChartIndex n) (d : DirectionFactor) (c : Coord n (.inr d)) :=
  selectDirection (rawDirections (chartFrame i).a (chartFrame i).b) d c

def directionGenerator (i : SchemeChartIndex n) (d : DirectionFactor) : ChartRing i :=
  algebraMap _ (ChartRing i) (directionEntry i d (pack (chartFrame i).key (.inr d)))

theorem direction_value (i : SchemeChartIndex n) (d : DirectionFactor) (c : Coord n (.inr d)) :
    chartValue i (directionEntry i d c) =
      (baseKey (chartFrame i).key)⁻¹ * projectiveFactor (.inr d) c := by
  have hb : chartValue i ∘ (chartFrame i).b = baseScale i * (fun _ => 1) := by
    funext a
    rw [Pi.mul_apply,mul_one]
    rfl
  have he : chartValue i (directionEntry i d c) =
      selectDirection (rawDirections (chartValue i ∘ (chartFrame i).a)
        (chartValue i ∘ (chartFrame i).b)) d c := by
    cases d <;> simp only [directionEntry,selectDirection,factorValue,rawDirections,padding,
      Function.comp_apply,map_prod,map_mul,map_sub,apply_ite (chartValue i)]
  rw [he,chartValue_numerators,hb,rawDirections_scale,baseScale_prod]
  cases d <;> rfl

theorem direction_generator_ne (i : SchemeChartIndex n) (d : DirectionFactor) :
    directionGenerator i d ≠ 0 := by
  apply (map_ne_zero_iff _ (chartEmbedding_injective i)).mp
  change chartValue i _ ≠ 0
  rw [direction_value]
  exact mul_ne_zero (inv_ne_zero (key_ne i).1) (pivotFactor_ne i _)

theorem direction_principal (i : SchemeChartIndex n) (d : DirectionFactor) (c : Coord n (.inr d)) :
    algebraMap _ (ChartRing i) (directionEntry i d c) =
      directionGenerator i d * chartFactor i (.inr d) c := by
  apply chartEmbedding_injective i
  rw [map_mul,chartFactor_ratio]
  change chartValue i _ = chartValue i _ * _
  rw [direction_value,direction_value,mul_assoc]
  change _ = _ * (pivotFactor (chartFrame i).key (.inr d) * _)
  rw [mul_div_cancel₀ _ (pivotFactor_ne i _)]


def directionIdeal (i : SchemeChartIndex n) (d : DirectionFactor) : Ideal (ChartRing i) :=
  Ideal.span (Set.range (fun c => algebraMap _ (ChartRing i) (directionEntry i d c)))

theorem direction_ideal (i : SchemeChartIndex n) (d : DirectionFactor) :
    directionIdeal i d = Ideal.span {directionGenerator i d} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨c,rfl⟩
    dsimp only
    rw [direction_principal]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨pack (chartFrame i).key (.inr d),rfl⟩

theorem direction_product (i : SchemeChartIndex n) :
    directionIdeal i .diagonal = directionIdeal i .zero * directionIdeal i .pole *
      directionIdeal i .one * Ideal.span {algebraMap _ (ChartRing i) (diagonalEquation i)} := by
  simp only [direction_ideal,Ideal.span_singleton_mul_span_singleton]
  let : IsDomain (ChartRing i) := Function.Injective.isDomain _ (chartEmbedding_injective i)
  have he := diagonal_local i
  dsimp only at he
  unfold directionGenerator directionEntry
  rw [←map_mul,←map_mul]
  exact Ideal.span_singleton_eq_span_singleton.mpr he


theorem chart_base_choice (i : SchemeChartIndex n) (a : Fin n) :
    algebraMap _ (ChartRing i)
      (if (chartFrame i).key.1 a then (chartFrame i).a a else (chartFrame i).b a) = 1 := by
  rw [←chartPull_base]
  apply chartEmbedding_injective i
  have h := chartFactor_ratio i (.inl a) (pack (chartFrame i).key (.inl a))
  rw [show projectiveFactor (.inl a) (pack (chartFrame i).key (.inl a)) =
    pivotFactor (chartFrame i).key (.inl a) from rfl,div_self (pivotFactor_ne i _)] at h
  rw [map_one]
  exact h

theorem chart_padding_one (i : SchemeChartIndex n) (s : Finset (Fin n)) :
    algebraMap _ (ChartRing i) (padding (chartFrame i).a (chartFrame i).b s
      (chartFrame i).key.1) = 1 := by
  rw [padding,map_prod]
  exact Finset.prod_eq_one fun a _ => chart_base_choice i a

theorem unpadded_span (i : SchemeChartIndex n) {J : Type} (s : J → Finset (Fin n))
    (f : J → BaseRing n) :
    let φ := algebraMap (BaseRing n) (ChartRing i)
    Ideal.span (Set.range (fun z : J × Choice n =>
      φ (f z.1 * padding (chartFrame i).a (chartFrame i).b (s z.1) z.2))) =
      Ideal.span (Set.range (fun a => φ (f a))) := by
  intro φ
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨a,c⟩,rfl⟩
    dsimp only
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply Ideal.subset_span
    refine ⟨⟨a,(chartFrame i).key.1⟩,?_⟩
    dsimp only
    rw [map_mul,chart_padding_one,mul_one]


theorem base_ideal_product (i : SchemeChartIndex n) :
    let φ := algebraMap (BaseRing n) (ChartRing i)
    let a := (chartFrame i).a
    let b := (chartFrame i).b
    Ideal.span (Set.range (fun u : Fin n × Fin n => φ (a u.1*b u.2-a u.2*b u.1))) =
      Ideal.span (Set.range (fun j => φ (a j))) * Ideal.span (Set.range (fun j => φ (b j))) *
        Ideal.span (Set.range (fun j => φ (a j-b j))) * Ideal.span {φ (diagonalEquation i)} := by
  intro φ a b
  have h₁ : directionIdeal i .zero = Ideal.span (Set.range (fun j => φ (a j))) :=
    unpadded_span i (fun j => {j}) a
  have h₂ : directionIdeal i .pole = Ideal.span (Set.range (fun j => φ (b j))) :=
    unpadded_span i (fun j => {j}) b
  have h₃ : directionIdeal i .one = Ideal.span (Set.range (fun j => φ (a j-b j))) :=
    unpadded_span i (fun j => {j}) (fun j => a j-b j)
  have h₄ : directionIdeal i .diagonal =
      Ideal.span (Set.range (fun u : Fin n × Fin n => φ (a u.1*b u.2-a u.2*b u.1))) :=
    unpadded_span i (fun u : Fin n × Fin n => {u.1,u.2}) (fun u => a u.1*b u.2-a u.2*b u.1)
  rw [← h₁,← h₂,← h₃,← h₄,direction_product]

end SelmerRank.HigherRecord
