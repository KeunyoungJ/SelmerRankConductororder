import SelmerRank.HigherRecordNorm
import SelmerRank.HigherClearing
import SelmerRank.CubicBodyTail

/-! The full selected norm on a beta lattice is bounded by the square
record of an integral vector after a fixed clearing of denominators. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherSiegel

variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

theorem selected_le_square (x : AdelicVectors K (n+1)) (z : Fin (n+1) → 𝓞 K)
    (d : K) (hd : d ≠ 0)
    (h : ∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) = algebraMap K (LocalField v) d)
    (ho : ∀ v, coeffOrder v d ≤ coeffOrder v (algebraMap (𝓞 K) K (D.eval z)))
    (hS : ∀ v ∈ S, 2 ≤ coeffOrder v (algebraMap (𝓞 K) K (D.eval z))) :
    size D S x (D.activePrimes S x) ≤ ((D.squareDiscIdeal z).absNorm:ℝ) := by
  obtain ⟨hn,hfin,horder⟩ := local_order D x d hd h
  let U := D.activePrimes S x
  change ((idealOfOrders (D.selectedOrder S x U)).absNorm:ℝ) ≤
      ((idealOfOrders (D.squareDiscOrder z)).absNorm:ℝ)
  rw [idealOfOrders_norm _ (D.selectedOrder_cofinite S x U), idealOfOrders_norm _ (D.squareDiscOrder_cofinite z)]
  refine orderProduct_mono _ _ ((D.selectedOrder_cofinite S x U).mono fun v hv => by rw [hv]; rfl)
    ((D.squareDiscOrder_cofinite z).mono fun v hv => by rw [hv]; rfl) fun v => ?_
  rw [selectedOrder,squareDiscOrder]
  by_cases hv : v ∈ S ∪ U
  · have hr := (horder v).trans_le (ho v)
    have h₂ : 2 ≤ (coeffOrder v (algebraMap (𝓞 K) K (D.eval z))).toNat := by
      rcases Finset.mem_union.mp hv with hs|hu
      · have := hS v hs
        omega
      · have he := (D.activePrimes_mem S x hfin v).mp hu
        have hh := ((localResidueIdeal_iff v 2 _).mp he.1).resolve_left (hn v)
        omega
    rw [ite_eq_left hv,ite_eq_left (Or.inr h₂)]
    omega
  rw [ite_eq_right hv]
  exact Nat.cast_nonneg _

omit [NumberField K] in
theorem clearing_eval (u : 𝓞 K) (y : Fin (n+1) → K) (z : Fin (n+1) → 𝓞 K)
    (hz : ∀ i, (z i:K) = (u:K) * y i) :
    algebraMap (𝓞 K) K (D.eval z) = (u:K)^e * D.eval y := by
  unfold HomogeneousDiscriminant.eval
  rw [D.eval_map, show (fun i => algebraMap (𝓞 K) K (z i)) = fun i => (u:K)*y i from funext hz,
    homogeneous_evaluation_scale D.poly_homogeneous]

theorem clearing_bound (he : 2 ≤ e) (x : AdelicVectors K (n+1))
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (hS : ∀ v ∈ S, 1 ≤ coeffOrder v (u:K))
    (y : Fin (n+1) → K) (hy : D.eval y ≠ 0)
    (z : Fin (n+1) → 𝓞 K) (hz : ∀ i, (z i:K) = (u:K) * y i)
    (h : ∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) = algebraMap K (LocalField v) (D.eval y)) :
    D.eval z ≠ 0 ∧ size D S x (D.activePrimes S x) ≤ ((D.squareDiscIdeal z).absNorm:ℝ) := by
  have hd := clearing_eval D u y z hz
  refine ⟨fun h₀ => mul_ne_zero (pow_ne_zero e hu) hy (hd.symm.trans (by rw [h₀,map_zero])),
    selected_le_square D S x z _ hy h ?_ ?_⟩
  · intro v
    rw [hd,coeffOrder_mul v (pow_ne_zero e hu) hy,coeffOrder_pow v hu]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (globalInteger_coeffOrder_nonneg v u))
  · intro v hv
    have hO := (local_order D x _ hy h).2.2 v
    rw [hd,coeffOrder_mul v (pow_ne_zero e hu) hy,coeffOrder_pow v hu]
    have h₁ := mul_le_mul_of_nonneg_left (hS v hv) (Nat.cast_nonneg (α:=ℤ) e)
    omega


variable {m : ℕ}

theorem clearing_scalar (a : K) (ha : a ≠ 0) :
    ∃ u : 𝓞 K, (u:K) ≠ 0 ∧ (∀ v ∈ S, 1 ≤ coeffOrder v (u:K)) ∧
      ∀ y : Fin m → K, Cleared a y →
        ∃ z : Fin m → 𝓞 K, (∀ i, (z i:K) = (u:K) * y i) ∧
          ∀ v ∈ S, ∀ i, residueMap v (z i) = 0 := by
  obtain ⟨r,s,hs,he⟩ := IsFractionRing.div_surjective (A:=𝓞 K) a
  have hs' : (s:K) ≠ 0 := fun h => nonZeroDivisors.ne_zero hs (RingOfIntegers.coe_injective h)
  have hr : (r:K) ≠ 0 := by
    intro h
    exact ha (he.symm.trans (by rw [show algebraMap (𝓞 K) K r = 0 from h,zero_div]))
  choose p hp hp' using fun v : FinitePrime K => Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let t := ∏ v ∈ S, p v
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => hp' v)
  have hu : ((t*r:𝓞 K):K) ≠ 0 := fun h =>
    (mul_ne_zero ht (fun h => hr (by rw [h]; rfl))) (RingOfIntegers.coe_injective h)
  have hd (v : FinitePrime K) (hv : v ∈ S) (b : 𝓞 K) : t*b ∈ v.asIdeal :=
    Ideal.mem_of_dvd _ ((Finset.dvd_prod_of_mem p hv).trans (dvd_mul_right _ _)) (hp v)
  refine ⟨t*r,hu,fun v hv => ?_,fun y hy => ?_⟩
  · have hj := (v.valuation_lt_one_iff_mem (K:=K) (r:=t*r)).mpr (hd v hv r)
    rw [valuation_eq_exp_coeffOrder v hu,←WithZero.exp_zero,WithZero.exp_lt_exp] at hj
    omega
  · choose b hb using fun i => (FractionalIdeal.mem_coeIdeal _).mp (hy i)
    refine ⟨fun i => t*(s*b i),fun i => ?_,fun v hv i =>
      (residueMap_eq_zero v _).mpr (hd v hv _)⟩
    change algebraMap (𝓞 K) K (t*(s*b i)) = algebraMap (𝓞 K) K (t*r) * y i
    rw [map_mul,map_mul,map_mul,(hb i).2,←he]
    field_simp

theorem clearing_box (u : 𝓞 K) (R α β : ℝ) (h : α < β) :
    ∃ Z₀ : ℝ, ∀ Z ≥ Z₀, 0 < Z → ∀ (y : Fin (n+1) → K) (z : Fin (n+1) → 𝓞 K),
      (∀ i, (z i:K) = (u:K) * y i) →
      (∀ i, ‖mixedEmbedding K (y i)‖ ≤ R * Z^α) →
      ∀ i, z i ∈ integralArchBox (Z^β) := by
  obtain ⟨Z₀,hZ₀⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop (‖mixedEmbedding K (u:K)‖ * R)))
  refine ⟨Z₀,fun Z hz hz' y z he hy i => ?_⟩
  change ‖mixedEmbedding K (z i:K)‖ ≤ _
  rw [he,map_mul,show β = β - α + α by ring,Real.rpow_add hz']
  apply (norm_mul_le _ _).trans
  refine (mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hZ₀ Z hz) (by positivity)


open Asymptotics

theorem small_pair_count (I : IntegralInvariantDiscriminant D)
    (h6 : ∀ v : FinitePrime K, v ∉ D.exceptionalPlaces K → (6:𝓞 K) ∉ v.asIdeal)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (δ b B c₁ c₂ : ℝ) (hδ : δ < 1/4) (hb : 0 ≤ b) (hba : b ≤ δ/2) (hB : 0 < B) (hc : 0 < c₁) :
    ∃ M Z₀ : ℝ, 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀, ∀ T > 0, ∃ p : Finset (Pair K),
      (p.card:ℝ) ≤ M*Z^((1-δ/4)*(5/6)+b/6) ∧
      (∀ y ∈ p, orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z) ∧
      ∀ (x : Fin (n+1) → 𝓞 K) (hx : D.eval x ≠ 0),
        ((D.badIdeal x).val.absNorm:ℝ) ≤ Z^b → Z^δ < ((D.squareDiscIdeal x).absNorm:ℝ) →
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (D.eval x))) ≤ B*Z →
        (∀ v : InfinitePlace K, c₁*T ≤ archLocalHeight (I.pairOfVector x hx) v ∧
          archLocalHeight (I.pairOfVector x hx) v ≤ c₂*T) → I.pairOfVector x hx ∈ p := by
  obtain ⟨M,hM,hpairs⟩ := boundedInvariantPair_count hC negative h c₁ c₂ hc
  obtain ⟨d,hd,hden⟩ := actualUnweightedDenominator hBW hA hC hst hP negative h
  have hpos := centralCountConstant_positive hC hst
  have hden' := (denominator_equiv hpos hd hden).isBigO
  obtain ⟨C,hC',hcount⟩ := hden'.exists_nonneg
  have ht : Tendsto (fun Z : ℝ => B*Z^(1-δ/4)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-δ/4)).const_mul_atTop hB
  obtain ⟨Z₀,hZ₀⟩ := eventually_atTop.mp (ht.eventually hcount.bound)
  refine ⟨M*C*centralCountConstant hC*B^(5/6:ℝ),max 2 Z₀,by positivity,le_max_left _ _,?_⟩
  intro Z hZ T hT
  have hz : 1 ≤ Z := by linarith [le_max_left (2:ℝ) Z₀]
  have hz' := zero_lt_one.trans_le hz
  let X := BoundedInvariantPair hC (B*Z^(1-δ/4)) (Z^(b/12)) c₁ c₂ T
  obtain ⟨hfin,hnum⟩ := hpairs (B*Z^(1-δ/4)) (Z^(b/12)) T (Real.one_le_rpow hz (by positivity)) hT
  let : Fintype X := Fintype.ofFinite _
  let P := Finset.univ.image (fun x : X => x.val)
  let p := P.filter (fun y => orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z)
  refine ⟨p,?_,fun _ hy => (Finset.mem_filter.mp hy).2,?_⟩
  · have hp : p.card ≤ Nat.card X := by
      rw [Nat.card_eq_fintype_card,←Finset.card_univ]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_image_le
    have hden₀ := hZ₀ Z ((le_max_right _ _).trans hZ)
    change ‖((sample ((actualConductorData hC).family negative) h (B*Z^(1-δ/4))).card:ℝ)‖ ≤
      C*‖centralCountConstant hC*(B*Z^(1-δ/4))^(5/6:ℝ)‖ at hden₀
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hden₀
    refine (show (p.card:ℝ) ≤ Nat.card X by exact_mod_cast hp).trans (hnum.trans ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden₀ hM) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hB.le (by positivity),←Real.rpow_mul hz'.le,
      ←Real.rpow_mul_natCast hz'.le,Real.rpow_add hz',show b/12*((2:ℕ):ℝ)=b/6 by push_cast; ring]
    ring
  · intro x hx hb₀ hL hd₀ harch
    let c := I.integralContentOfVector x hx
    have hc₀ : c ≠ 0 := idealOfOrders_nonzero _ ((contentOrder_cofinite
      (I.pairOfVector x hx)).mono fun v h => by simp [h])
    have hcut := I.smallBad_conductor_cutoff hC x hx h6 Z δ b B hz hba hd₀ hb₀ hL
    have hpow := Real.rpow_le_rpow (by positivity) (I.smallBad_contentNorm x hx (Z^b) hb₀)
      (show 0 ≤ (1/12:ℝ) by norm_num)
    change ((c.absNorm:ℝ)^12)^(1/12:ℝ) ≤ _ at hpow
    rw [←Real.rpow_natCast_mul (by positivity : 0≤(c.absNorm:ℝ)),←Real.rpow_mul hz'.le] at hpow
    norm_num at hpow
    let hmem : X := ⟨I.pairOfVector x hx,hcut,⟨⟨c,hc₀⟩,by simpa [div_eq_mul_inv] using hpow,
        (I.integralContentOfVector_coe x hx).symm⟩,harch⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨hmem,Finset.mem_univ _,rfl⟩,?_⟩
    rw [I.pairOfVector_discriminant]
    exact hd₀

end SelmerRank.HigherRecord
