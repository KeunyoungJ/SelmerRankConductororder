import SelmerRank.HigherProjectivePoint

/-! Principalization of the four systems over a local domain.
The chosen primitive directions give a normalized Segre vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ}

theorem principal_pivot [IsLocalRing R] {C : Type} [Fintype C] (v : C → R)
    (g : R) (hg : g ≠ 0) (h : Ideal.span (Set.range v) = Ideal.span {g}) :
    ∃ j, v j ≠ 0 ∧ ∀ i, v j ∣ v i := by
  have hd (i) : g ∣ v i := by
    apply Ideal.mem_span_singleton.mp
    rw [←h]
    exact Ideal.subset_span (Set.mem_range_self i)
  choose w hw using hd
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show g ∈ Ideal.span (Set.range v) from h.symm ▸ Ideal.subset_span (Set.mem_singleton g))
  have he : ∑ i, c i * w i = 1 := by
    apply mul_left_cancel₀ hg
    rw [Finset.mul_sum,mul_one]
    refine Eq.trans ?_ hc
    exact Finset.sum_congr rfl fun i _ => by rw [hw i]; ring
  obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum (show IsUnit (∑ i, c i * w i) by
    rw [he]
    exact isUnit_one)
  have hu := isUnit_of_mul_isUnit_right hj
  refine ⟨j,?_,fun i => ?_⟩
  · rw [hw]
    exact mul_ne_zero hg hu.ne_zero
  · rw [hw i,hw j]
    exact mul_dvd_mul_left _ hu.dvd

def principalDirections (a b : Fin n → R) : Prop :=
  ∀ d : DirectionFactor, ∃ g : R, g ≠ 0 ∧
    Ideal.span (Set.range (selectDirection (rawDirections a b) d)) = Ideal.span {g}

theorem primitive_directions [IsLocalRing R] (a b : Fin n → R) (h : principalDirections a b) :
    ∃ (v : Directions n R) (g : DirectionFactor → R), (∀ d, g d ≠ 0) ∧
      (∀ d, ∃ j, selectDirection v d j = 1) ∧
      ∀ d c, selectDirection (rawDirections a b) d c = g d * selectDirection v d c := by
  have hp (d : DirectionFactor) : ∃ j, selectDirection (rawDirections a b) d j ≠ 0 ∧
      ∀ c, selectDirection (rawDirections a b) d j ∣ selectDirection (rawDirections a b) d c := by
    let := Fintype.ofFinite (Coord n (.inr d))
    exact principal_pivot (selectDirection (rawDirections a b) d)
      (h d).choose (h d).choose_spec.1 (h d).choose_spec.2
  choose j hj hd using hp
  choose w hw using hd
  let v : Directions n R := ⟨w .zero,w .pole,w .one,w .diagonal⟩
  refine ⟨v,fun d => selectDirection (rawDirections a b) d (j d),hj,fun d => ⟨j d,?_⟩,fun d c => ?_⟩
  · have he := mul_left_cancel₀ (hj d) ((hw d (j d)).symm.trans (mul_one _).symm)
    cases d <;> exact he
  · have he := hw d c
    cases d <;> exact he


omit [IsDomain R]

theorem primitive_segre_unit (a b : Fin n → R) (v : Directions n R)
    (hb : ∀ i, IsUnit (a i) ∨ IsUnit (b i))
    (hv : ∀ d, ∃ j, selectDirection v d j = 1) :
    ∃ k, IsUnit (segre a b v k) := by
  let c : Choice n := fun i => decide (IsUnit (a i))
  choose j hj using hv
  refine ⟨(c,j .zero,j .pole,j .one,j .diagonal),?_⟩
  change IsUnit ((∏ i, if c i then a i else b i) *
    (selectDirection v .zero (j .zero) * selectDirection v .pole (j .pole) *
      selectDirection v .one (j .one) * selectDirection v .diagonal (j .diagonal)))
  simp only [hj,mul_one]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  by_cases h : IsUnit (a i)
  · simp [c,h]
  · simpa [c,h] using (hb i).resolve_left h

theorem primitive_segre_scale (a b : Fin n → R) (v : Directions n R) (g : DirectionFactor → R)
    (hv : ∀ d c, selectDirection (rawDirections a b) d c = g d * selectDirection v d c)
    (k : Index n) :
    segre a b (rawDirections a b) k =
      (g .zero * g .pole * g .one * g .diagonal) * segre a b v k := by
  simp only [segre,Directions.tensor]
  rw [show (rawDirections a b).zero k.2.1 = _ from hv .zero k.2.1,
    show (rawDirections a b).pole k.2.2.1 = _ from hv .pole k.2.2.1,
    show (rawDirections a b).one k.2.2.2.1 = _ from hv .one k.2.2.2.1,
    show (rawDirections a b).diagonal k.2.2.2.2 = _ from hv .diagonal k.2.2.2.2]
  simp only [selectDirection,factorValue]
  ring

theorem raw_segre_map {S : Type} [CommRing S] (φ : R →+* S) (a b : Fin n → R) (k : Index n) :
    φ (segre a b (rawDirections a b) k) =
      segre (φ ∘ a) (φ ∘ b) (rawDirections (φ ∘ a) (φ ∘ b)) k := by
  simp only [segre,Directions.tensor,rawDirections,padding,map_mul,map_sub,map_prod,
    apply_ite φ,Function.comp_apply]


variable {K : Type} [Field K]

variable [IsDomain R]
theorem primitive_segre_generic (φ : R →+* K) (hφ : Function.Injective φ)
    (a b : Fin n → R) (hb : ∀ i, φ (b i) ≠ 0)
    (v : Directions n R) (g : DirectionFactor → R) (hg : ∀ d, g d ≠ 0)
    (hv : ∀ d c, selectDirection (rawDirections a b) d c = g d * selectDirection v d c) :
    ∃ l : K, l ≠ 0 ∧ ∀ k, φ (segre a b v k) = l * affine (fun i => φ (a i) / φ (b i)) k := by
  let x : Fin n → K := fun i => φ (a i) / φ (b i)
  let u := φ ∘ b
  let c := g .zero * g .pole * g .one * g .diagonal
  have hc : φ c ≠ 0 := (map_ne_zero_iff _ hφ).mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hg _) (hg _)) (hg _)) (hg _))
  have hu : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  refine ⟨(∏ i, u i)^5 / φ c, div_ne_zero (pow_ne_zero _ hu) hc, fun k => ?_⟩
  have hx : u * x = φ ∘ a := by
    funext i
    exact mul_div_cancel₀ _ (hb i)
  have he := segre_raw_scale x (fun _ => 1) u k
  rw [hx,show u * (fun _ => 1) = u from mul_one u,rawDirections_affine] at he
  have h := congrArg φ (primitive_segre_scale a b v g hv k)
  rw [raw_segre_map,map_mul] at h
  change _ = φ c * _ at h
  rw [he] at h
  rw [div_mul_eq_mul_div,eq_div_iff hc,mul_comm]
  exact h.symm


theorem primitive_segre_exists [IsLocalRing R] (φ : R →+* K) (hφ : Function.Injective φ)
    (a b : Fin n → R) (hb : ∀ i, φ (b i) ≠ 0)
    (hu : ∀ i, IsUnit (a i) ∨ IsUnit (b i)) (h : principalDirections a b) :
    ∃ (z : Index n → R) (k : Index n) (l : K), z k = 1 ∧ l ≠ 0 ∧
      ∀ j, φ (z j) = l * affine (fun i => φ (a i) / φ (b i)) j := by
  obtain ⟨v,g,hg,hv,he⟩ := primitive_directions a b h
  obtain ⟨k,⟨u,hu'⟩⟩ := primitive_segre_unit a b v hu hv
  obtain ⟨c,hc,hs⟩ := primitive_segre_generic φ hφ a b hb v g hg he
  let z : Index n → R := fun j => ↑(u⁻¹) * segre a b v j
  refine ⟨z,k,φ ↑(u⁻¹) * c,?_,mul_ne_zero ((u⁻¹).isUnit.map φ).ne_zero hc,fun j => ?_⟩
  · rw [show z k = ↑(u⁻¹) * segre a b v k from rfl,←hu',Units.inv_mul]
  · rw [show z j = ↑(u⁻¹) * segre a b v j from rfl,map_mul,hs,mul_assoc]

end SelmerRank.HigherRecord
