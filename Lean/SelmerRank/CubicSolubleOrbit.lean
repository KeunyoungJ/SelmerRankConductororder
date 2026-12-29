import SelmerRank.CubicShellMass
import SelmerRank.CubicDescent

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MulAction MeasureTheory
open scoped Classical MatrixGroups NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]

abbrev CubicSolubleFiber (p : Pair K) :=
  {f : TernaryCubic K // ∃ hd : ternaryCubicDiscriminant f.coordinates ≠ 0,
    cubicNormalizedPair f hd = p ∧ ∀ v, (cubicAdelicModel f v).HasPoint}

abbrev CubicSolubleOrbits (p : Pair K) :=
  Quotient (Setoid.comap (fun f : CubicSolubleFiber p => f.val)
    (orbitRel (PGL(Fin 3,K))ᵐᵒᵖ (TernaryCubic K)))

theorem cubicSolubleOrbit_invariants (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    {p : Pair K} (f : CubicSolubleFiber p) (x : TernaryCubic K)
    (hx : x ∈ MulAction.orbit (PGL(Fin 3,K))ᵐᵒᵖ f.val) :
    ∃ hd : ternaryCubicDiscriminant x.coordinates ≠ 0,
      cubicNormalizedPair x hd = p ∧ ∀ v, (cubicAdelicModel x v).HasPoint := by
  obtain ⟨g,hg⟩ := hx
  change g • f.val = x at hg
  obtain ⟨hf,hp,hs⟩ := f.property
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  have hd : ternaryCubicDiscriminant x.coordinates ≠ 0 := by
    obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.unop
    rw [←hg,←show op (ProjGenLinGroup.mk G) = g from unop_injective hG,cubicProjective_smul_mk,
      TernaryCubic.transform_disc v₀ (hInv v₀) _ _ G.det_ne_zero]
    exact hf
  refine ⟨hd,(cubicTailPair_eq hInv hd hf g hg).trans hp,fun v => ?_⟩
  rw [←hg,cubicAdelicModel_smul]
  change ((cubicAdelicDiagonal g v) • cubicAdelicModel f.val v).HasPoint
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective (cubicAdelicDiagonal g v).unop
  rw [←show op (ProjGenLinGroup.mk G) = cubicAdelicDiagonal g v from unop_injective hG,
    cubicProjective_smul_mk]
  exact (hs v).transform _ G.det_ne_zero

theorem cubicSolubleOrbit_arrival (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (a : IntegralContent K) {p : Pair K} (ha : contentIdeal p = (a.val : NFFractionalIdeal K))
    (f : CubicSolubleFiber p) :
    ∃ q : CubicAdelicClass K, Nonempty (CubicBetaIntegralPoint q f.val) := by
  obtain ⟨hd,hp,hs⟩ := f.property
  have h := cubicIntegralArrival hInv f.val hd a (by rw [hp]; exact ha) hs
  let e := (cubicAdelicAdmissible_card hInv f.val hd h).2.1.some.out
  obtain ⟨q,u,g,he⟩ := cubicAdelicNormalizedBeta_cover e.val
  have hi := e.property
  rw [he,mul_smul,mul_smul,←cubicAdelicModel_smul] at hi
  exact ⟨q,⟨⟨g • f.val,⟨g,rfl⟩,(cubicAdelicIntegral_smul_iff u.val u.property _).mp hi⟩⟩⟩

theorem cubicSolubleOrbit_injective {p : Pair K} (o o' : CubicSolubleOrbits p)
    (x : TernaryCubic K) (hx : x ∈ MulAction.orbit (PGL(Fin 3,K))ᵐᵒᵖ o.out.val)
    (hx' : x ∈ MulAction.orbit (PGL(Fin 3,K))ᵐᵒᵖ o'.out.val) : o = o' := by
  rw [←Quotient.out_eq o,←Quotient.out_eq o']
  apply Quotient.sound
  exact (orbitRel (PGL(Fin 3,K))ᵐᵒᵖ (TernaryCubic K)).trans
    ((orbitRel (PGL(Fin 3,K))ᵐᵒᵖ (TernaryCubic K)).symm hx) hx'

theorem cubicSolubleOrbit_count_class (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (a : IntegralContent K) (ε : ℝ) (he : 0 < ε)
    (q : CubicAdelicClass K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Z > (0:ℝ), ∀ p : Pair K, quarticShellSlice a Z (archPairOf p) →
      ∀ {X : Type} (i : X → CubicSolubleOrbits p) (_hi : Function.Injective i)
        (f : X → CubicBodyPoint q)
        (_hmem : ∀ u, (f u).val ∈ MulAction.orbit (PGL(Fin 3,K))ᵐᵒᵖ (i u).out.val),
      Finite X ∧ (Nat.card X:ℝ) ≤ D * Z^ε := by
  obtain ⟨d,hd,hcount⟩ := CubicRational.count hInv C hf ε he
  obtain ⟨c,_⟩ := cubicRecordClearing_exists q ∅ ∅
  obtain ⟨B,b,b',hB,_,hbound⟩ := c.bounds a
  refine ⟨d*B^ε,mul_nonneg hd (Real.rpow_nonneg hB.le _),?_⟩
  intro Z hZ p hp X i hi f hmem
  rw [mul_assoc,←Real.mul_rpow hB.le hZ.le]
  have hnorm (o : X) := cubicSolubleOrbit_invariants hInv (i o).out _ (hmem o)
  let y := fun o => c.point (f o)
  have hy (o : X) := c.ne _ (hnorm o).choose
  have heq (o : X) : ternaryCubicExplicitInvariantPair.pairOfVector (y o) (hy o) =
      twistPair c.factor p :=
    (c.pair _ (hnorm o).choose).trans (congrArg (twistPair c.factor) (hnorm o).choose_spec.1)
  by_cases hX : Nonempty (X)
  · let o := hX.some
    have hD : orderProduct (fun v => coeffOrder v (shortCurve (twistPair c.factor p)).Δ) ≤ B*Z := by
      rw [←heq o,ternaryCubicExplicitInvariantPair.pairOfVector_discriminant]
      exact (hbound Z hZ _ (hnorm o).choose (by rw [(hnorm o).choose_spec.1]; exact hp)).1
    apply hcount _ (mul_pos hB hZ).le _ hD y hy heq
    intro u v huv
    obtain ⟨g,hg⟩ := huv
    change g • cubicIntegralModel (y v) = cubicIntegralModel (y u) at hg
    rw [c.model,c.model] at hg
    obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.unop
    rw [←show op (ProjGenLinGroup.mk G) = g from unop_injective hG,
      cubicProjective_smul_mk,TernaryCubic.scale_transform] at hg
    have h' := congrArg (fun z : TernaryCubic K => z.scale (c.d:K)⁻¹) hg
    simp only [TernaryCubic.scale_scale,inv_mul_cancel₀ c.hd,TernaryCubic.scale_one] at h'
    apply hi
    refine cubicSolubleOrbit_injective (i u) (i v) _ (hmem u) ?_
    obtain ⟨g',hg'⟩ := hmem v
    change g' • (i v).out.val = (f v).val at hg'
    refine ⟨op (ProjGenLinGroup.mk G)*g',?_⟩
    change (op (ProjGenLinGroup.mk G)*g') • (i v).out.val = (f u).val
    rw [mul_smul,hg',cubicProjective_smul_mk]
    exact h'
  · let : IsEmpty (X) := not_nonempty_iff.mp hX
    refine ⟨inferInstance,?_⟩
    rw [show Nat.card (X) = 0 by simp,Nat.cast_zero]
    exact mul_nonneg hd (Real.rpow_nonneg (mul_pos hB hZ).le _)

theorem cubicOrbit_partition_bound {I X : Type} [Fintype I] (j : X → I)
    (D : I → ℝ) (h : ∀ q, Finite {x // j x = q} ∧ (Nat.card {x // j x = q}:ℝ) ≤ D q) :
    Finite X ∧ (Nat.card X:ℝ) ≤ ∑ q, D q := by
  let : ∀ q, Finite {x // j x = q} := fun q => (h q).1
  let i : X → Σ q, {x // j x = q} := fun x => ⟨j x,x,rfl⟩
  have hi : Function.Injective i := fun _ _ h => congrArg (fun z : Σ q, {x // j x = q} => z.2.val) h
  refine ⟨Finite.of_injective i hi,(Nat.cast_le.mpr (Nat.card_le_card_of_injective i hi)).trans ?_⟩
  rw [Nat.card_sigma,Nat.cast_sum]
  exact Finset.sum_le_sum fun q _ => (h q).2

theorem cubicOrbit_partition_count {I X Y : Type} [Fintype I] (P : I → X → Y → Prop)
    (h : ∀ x, ∃ q y, P q x y) (D : I → ℝ)
    (hcount : ∀ (q : I) {A : Type} (i : A → X) (_hi : Function.Injective i)
      (f : A → Y) (_hf : ∀ u, P q (i u) (f u)), Finite A ∧ (Nat.card A:ℝ) ≤ D q) :
    Finite X ∧ (Nat.card X:ℝ) ≤ ∑ q, D q := by
  choose j f hf using h
  apply cubicOrbit_partition_bound j D
  intro q
  apply hcount q Subtype.val Subtype.val_injective (fun x => f x.val)
  intro x
  have he := hf x.val
  rw [x.property] at he
  exact he

theorem cubicSolubleOrbit_count (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (a : IntegralContent K) (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Z > (0:ℝ), ∀ p : Pair K, contentIdeal p = (a.val : NFFractionalIdeal K) →
      quarticShellSlice a Z (archPairOf p) →
      Finite (CubicSolubleOrbits p) ∧ (Nat.card (CubicSolubleOrbits p):ℝ) ≤ D * Z^ε := by
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  choose D hD hclass using fun q => cubicSolubleOrbit_count_class hInv C hf a ε he q
  refine ⟨∑ q, D q,Finset.sum_nonneg (fun q _ => hD q),?_⟩
  intro Z hZ p ha hp
  rw [Finset.sum_mul]
  let Y := TernaryCubic K
  let P := fun (q : CubicAdelicClass K) (o : CubicSolubleOrbits p) (f : Y) =>
    f ∈ MulAction.orbit (PGL(Fin 3,K))ᵐᵒᵖ o.out.val ∧
      cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f)
  apply cubicOrbit_partition_count P
  · intro o
    obtain ⟨q,⟨x⟩⟩ := cubicSolubleOrbit_arrival hInv a ha o.out
    exact ⟨q,x.val,x.property⟩
  · intro q A i hi f hf'
    exact hclass q Z hZ p hp i hi (fun u => ⟨f u,(hf' u).2⟩) (fun u => (hf' u).1)

end SelmerRank.CubicPoint
