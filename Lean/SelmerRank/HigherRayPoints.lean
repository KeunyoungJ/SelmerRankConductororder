import SelmerRank.HigherRayGeometry

/-! Counting points in congruence classes with prescribed real signs. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry
variable {K : Type} [Field K] [NumberField K]

def rayPt (s : RealPlaces K → Bool) (J B : IntegralContent K) (r : 𝓞 K ⧸ B.val) (X : ℝ) : ℕ :=
  Nat.card {a : 𝓞 K // a ∈ J.val ∧ Ideal.Quotient.mk B.val a = r ∧
    embed a ∈ cut K (X*J.val.absNorm) ∩ raySector s}

theorem ray_pt_bijOn (s : RealPlaces K → Bool) {J B : IntegralContent K} (h : IsCoprime J.val B.val)
    {y : 𝓞 K} (hy : y ∈ J.val) (X : ℝ) :
    Set.BijOn (fun a : 𝓞 K => coords K (embed (a-y)))
      {a : 𝓞 K | a ∈ J.val ∧ Ideal.Quotient.mk B.val a = Ideal.Quotient.mk B.val y ∧
        embed a ∈ cut K (X*J.val.absNorm) ∩ raySector s}
      {x | x ∈ lattice (J*B) ∧ rayFamily s ((X*J.val.absNorm,embed y),x)} := by
  constructor
  · intro a ha
    refine ⟨(lattice_mem_iff _ _).mpr ?_,?_⟩
    · rw [Submonoid.coe_mul,Ideal.mul_eq_inf_of_isCoprime h]
      exact ⟨J.val.sub_mem ha.1 hy,Ideal.Quotient.eq.mp ha.2.1⟩
    · change (coords K).symm (coords K (embed (a-y))) + embed y ∈ cut K (X*J.val.absNorm) ∩ raySector s
      rw [(coords K).symm_apply_apply,map_sub,sub_add_cancel]
      exact ha.2.2
  constructor
  · exact (fun a _ b _ he => sub_left_inj.mp
      (embed_injective ((coords K).injective he)))
  · rintro x ⟨hx,hf⟩
    obtain ⟨a,ha,rfl⟩ := lattice_exists _ hx
    rw [Submonoid.coe_mul,Ideal.mul_eq_inf_of_isCoprime h,Ideal.mem_inf] at ha
    change (coords K).symm (coords K (embed a)) + embed y ∈ cut K (X*J.val.absNorm) ∩ raySector s at hf
    rw [(coords K).symm_apply_apply] at hf
    refine ⟨a+y,⟨J.val.add_mem ha.1 hy,?_,?_⟩,?_⟩
    · rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha.2,zero_add]
    · rw [map_add]
      exact hf
    · simp only [add_sub_cancel_right]

theorem ray_pt_eq (s : RealPlaces K → Bool) {J B : IntegralContent K} (h : IsCoprime J.val B.val)
    {y : 𝓞 K} (hy : y ∈ J.val) (X : ℝ) :
    rayPt s J B (Ideal.Quotient.mk B.val y) X =
      Nat.card {x // x ∈ lattice (J*B) ∧ rayFamily s ((X*J.val.absNorm,embed y),x)} :=
  Nat.card_congr (Set.BijOn.equiv _ (ray_pt_bijOn s h hy X))

theorem ray_pt_asymptotic (hBW : BarroeroWidmerInput) (B : IntegralContent K) :
    ∃ b : ℝ, ∀ J : IntegralContent K, IsCoprime J.val B.val →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ (r : 𝓞 K ⧸ B.val) (s : RealPlaces K → Bool),
      |(rayPt s J B r X:ℝ)-b*X| ≤ C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  refine ⟨volume.real (fundamentalCone.normLeOne K ∩ raySector (fun _ => false))/
    (B.val.absNorm*ZLattice.covolume (mixedEmbedding.integerLattice K)),?_⟩
  intro J h
  choose c hc hd using fun s => ray_discrepancy s hBW (J*B)
  let C := ∑ s, c s
  have hC : 0 ≤ C := Finset.sum_nonneg fun s _ => hc s
  have hJ : 1 ≤ (J.val.absNorm:ℝ) := by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hJ' := zero_lt_one.trans_le hJ
  refine ⟨C*(J.val.absNorm:ℝ)^(1-(Module.finrank ℚ K:ℝ)⁻¹),by positivity,?_⟩
  intro X hX r s
  obtain ⟨y,hy,rfl⟩ := exists_lift h r
  have hx : 1 ≤ X*J.val.absNorm := one_le_mul_of_one_le_of_one_le hX hJ
  have hx' := zero_lt_one.trans_le hx
  have ht := (hd s (X*J.val.absNorm) (embed y) hx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun s _ => hc s) (Finset.mem_univ s)) (by positivity))
  rw [latticeDiscrepancy,ray_family_volume s hx',lattice_covolume,Submonoid.coe_mul,map_mul,Nat.cast_mul,
    Real.mul_rpow (zero_le_one.trans hX) hJ'.le,mul_comm (X^(_ : ℝ)),←mul_assoc] at ht
  rw [ray_pt_eq s h hy]
  convert ht using 3
  field_simp

def rayPoints (B : IntegralContent K) (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))) (J : IntegralContent K)
    (X : ℝ) : Set (𝓞 K) :=
  {a | a ∈ J.val ∧ (Ideal.Quotient.mk B.val a,raySign (embed a)) ∈ T ∧ embed a ∈ cut K (X*J.val.absNorm)}

theorem rayPoints_count {J B : IntegralContent K} (h : IsCoprime J.val B.val)
    (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))) (X : ℝ) :
    Nat.card (rayPoints B T J X) = ∑ r ∈ T, rayPt r.2 J B r.1 X := by
  let A := {a : 𝓞 K | a ∈ J.val ∧ embed a ∈ cut K (X*J.val.absNorm)}
  let q := fun a : A => (Ideal.Quotient.mk B.val a.val,raySign (embed a.val))
  have hf (r) : {a | q a = r}.Finite := by
    apply Set.Finite.of_finite_image (f := fun a : A => a.val) _ Subtype.val_injective.injOn
    apply (pt_finite h r.1 X).subset
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a.property.1,(congrArg Prod.fst ha),a.property.2⟩
  have he (r) : Nat.card {a // q a = r} = rayPt r.2 J B r.1 X := by
    apply Nat.card_congr
    exact {
      toFun := fun a => ⟨a.val.val,a.val.property.1,congrArg Prod.fst a.property,a.val.property.2,congrArg Prod.snd a.property⟩
      invFun := fun a => ⟨⟨a.val,a.property.1,a.property.2.2.1⟩,Prod.ext a.property.2.1 a.property.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

  rw [← Finset.sum_congr rfl (fun r _ => he r),
    ← Finset.card_preimage_eq_sum_card_image_eq (f:=q) (fun r _ => hf r)]
  apply Nat.card_congr
  exact {
    toFun := fun a => ⟨⟨a.val,a.property.1,a.property.2.2⟩,a.property.2.1⟩
    invFun := fun a => ⟨a.val.val,a.val.property.1,a.property,a.val.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem rayPoints_asymptotic (hBW : BarroeroWidmerInput) (B : IntegralContent K)
    (T : Finset ((𝓞 K ⧸ B.val) × (RealPlaces K → Bool))) :
    ∃ b : ℝ, ∀ J : IntegralContent K, IsCoprime J.val B.val →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |(Nat.card (rayPoints B T J X):ℝ)-b*X| ≤ C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  obtain ⟨b,hb⟩ := ray_pt_asymptotic hBW B
  refine ⟨(T.card:ℝ)*b,?_⟩
  intro J h
  obtain ⟨C,hC,hp⟩ := hb J h
  refine ⟨(T.card:ℝ)*C,by positivity,?_⟩
  intro X hX
  rw [rayPoints_count h, Nat.cast_sum, mul_assoc, mul_assoc (T.card:ℝ) C,
    ←nsmul_eq_mul,←Finset.sum_const, ←Finset.sum_sub_distrib,←nsmul_eq_mul,←Finset.sum_const]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hp X hX r.1 r.2)

end SelmerRank.HigherRecord

