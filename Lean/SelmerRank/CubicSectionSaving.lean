import SelmerRank.CubicLocalCharts
import SelmerRank.CubicSectionBridge
import SelmerRank.DiscriminantLargePrimeSieve

/-!
A uniform local exclusion for the rational section in ar191.  The duplication
in the projective parametrization comes from nonidentity translations by
rational flexes, including at singular parameter values.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
noncomputable section
open Matrix MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.CubicSectionSaving
open CubicFlex

def residueCandidates (k : Type) [Field k] : Set (Fin 10 → k) :=
  {x | ternaryCubicDeltaStarData.eval x = 0 ∨ (TernaryCubic.ofCoordinates x).SectionEquivalent}

variable {k : Type} [Field k]

private theorem trans_preserves_infinite [Infinite k] (h₂ : (2:k) ≠ 0)
    (A B x y m : k) (hy : y ≠ 0) (he : y^2 = rhs A B x)
    (hm : 2*y*m = 3*x^2+A) (hs : m^2 = 3*x) :
    (sectionModel A B).transform (CubicFlex.trans x y m) = sectionModel A B := by
  apply TernaryCubic.eq_of_evalAt
  intro X Y Z
  rw [TernaryCubic.evalAt_transform,trans_det,section_eval,section_eval]
  let t := X-x*Z
  let u := Y-y*Z-m*t
  have h := trans_identity A B x y m he hm hs t u Z
  rw [show x*Z+t = X by unfold t; ring,show y*Z+m*t+u = Y by unfold u; ring] at h
  have hn : (2*y)^3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero h₂ hy)
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn,←h]
  congr 1 <;> simp [CubicFlex.trans,u,t] <;> ring

private theorem trans_preserves_any (h₂ : (2:k) ≠ 0)
    (A B x y m : k) (hy : y ≠ 0) (he : y^2 = rhs A B x)
    (hm : 2*y*m = 3*x^2+A) (hs : m^2 = 3*x) :
    (sectionModel A B).transform (CubicFlex.trans x y m) = sectionModel A B := by
  let φ := algebraMap k (AlgebraicClosure k)
  have hφ : (fun i => φ ((sectionModel A B).coordinates i)) =
      cubicWeierstrassCoordinates (φ A) (φ B) := by
    rw [sectionModel,TernaryCubic.coordinates_ofCoordinates]
    funext i
    fin_cases i <;> simp [cubicWeierstrassCoordinates]
  have hφ₂ : φ 2 = 2 := by rw [map_ofNat]
  have hφ₃ : φ 3 = 3 := by rw [map_ofNat]
  have htr : (CubicFlex.trans x y m).map φ = CubicFlex.trans (φ x) (φ y) (φ m) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CubicFlex.trans,hφ₂,hφ₃]
  apply CubicRational.baseChange_injective φ
  rw [CubicRational.baseChange,CubicSiegel.map_transform,CubicRational.baseChange,hφ,htr]
  refine trans_preserves_infinite (by simpa only [hφ₂] using (map_ne_zero_iff φ φ.injective).mpr h₂) _ _ _ _ _
    ((map_ne_zero_iff φ φ.injective).mpr hy) ?_ ?_ ?_
  · simpa [rhs] using congrArg φ he
  · simpa [hφ₂,hφ₃] using congrArg φ hm
  · simpa [hφ₃] using congrArg φ hs

private def param (z : kˣ × kˣ) : k × k :=
  let x := (z.1:k)^2/3
  let A := 2*(z.2:k)*z.1-3*x^2
  (A,(z.2:k)^2-x^3-A*x)

private theorem param_collision (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0) (z : kˣ × kˣ) :
    Nontrivial (Stab (param z).1 (param z).2) := by
  let x := (z.1:k)^2/3
  let y := (z.2:k)
  let m := (z.1:k)
  let g : GL (Fin 3) k := GeneralLinearGroup.mkOfDetNeZero (CubicFlex.trans x y m)
    (by rw [trans_det]; exact pow_ne_zero 3 (mul_ne_zero h₂ z.2.ne_zero))
  have hg : op (ProjGenLinGroup.mk g) ∈ Stab (param z).1 (param z).2 := by
    rw [MulAction.mem_stabilizer_iff,cubicProjective_smul_mk]
    apply trans_preserves_any h₂ _ _ x y m z.2.ne_zero
    · simp only [param,rhs,y,x]; ring
    · simp only [param,m,y,x]; ring
    · unfold x m; field_simp
  refine ⟨⟨1,⟨op (ProjGenLinGroup.mk g),hg⟩,?_⟩⟩
  intro he
  have he' : ProjGenLinGroup.mk (1 : GL (Fin 3) k) = ProjGenLinGroup.mk g :=
    (map_one _).trans (congrArg (fun a : Stab (param z).1 (param z).2 => a.val.unop) he)
  obtain ⟨u,hu⟩ := scalar_entries _ _ he'
  have h0 : u * (1 : Matrix (Fin 3) (Fin 3) k) 2 1 = 1 := hu 2 1
  simp at h0

open Polynomial in
private theorem param_fiber (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0) (p : k × k) :
    Nat.card {z : kˣ × kˣ // param z = p} ≤ 8 := by
  let P : Polynomial k := X^8 + C (18*p.1)*X^4 + C (108*p.2)*X^2 - C (27*p.1^2)
  have hd : P.natDegree = 8 := by unfold P; compute_degree!
  have hn : P ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; contradiction
  let S := P.roots.toFinset
  have hroot (z : kˣ × kˣ) (hz : param z = p) : (z.1:k) ∈ S := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp only [P,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_C,←hz,param]
    field_simp
    ring
  let f : {z : kˣ × kˣ // param z = p} → S := fun z => ⟨z.val.1,hroot _ z.property⟩
  have hi : Function.Injective f := by
    intro u v he
    have hm : (u.val.1:k) = v.val.1 := congrArg Subtype.val he
    have ha := congrArg Prod.fst (u.property.trans v.property.symm)
    simp only [param,hm,sub_left_inj] at ha
    exact Subtype.ext (Prod.ext (Units.ext hm) (Units.ext
      (mul_left_cancel₀ h₂ (mul_right_cancel₀ v.val.1.ne_zero ha))))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] at h
  exact h.trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hd.le))

private abbrev G (k : Type) [Field k] := (PGL(Fin 3,k))ᵐᵒᵖ
private abbrev orbit (p : k × k) := MulAction.orbit (G k) (sectionModel p.1 p.2)

variable [Finite k]

private theorem finite_group : Finite (G k) := by
  let : Finite (PGL(Fin 3,k)) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  exact Finite.of_equiv _ (MulOpposite.opEquiv (α:=PGL(Fin 3,k)))

private theorem group_bound (k : Type) [Field k] [Finite k] :
    Nat.card (G k) ≤ (Nat.card k)^8 := by
  let := Fintype.ofFinite k
  have h := CubicLocalCharts.card_proj_volume k
  dsimp only at h
  have hq : (1:ℝ) < Fintype.card k := by exact_mod_cast Fintype.one_lt_card (α:=k)
  have hq' : 0 < (Fintype.card k : ℝ) := by positivity
  have hi : (Fintype.card k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have h₁ : 0 ≤ 1 - (Fintype.card k:ℝ)⁻¹^3 :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) hi)
  have he : (Nat.card (PGL(Fin 3,k)) : ℝ) * (1/(Fintype.card k:ℝ)^8) ≤ 1 := by
    rw [h]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) h₁).trans
      (by rw [one_mul]; exact sub_le_self _ (by positivity))
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at he
  rw [Nat.card_congr (MulOpposite.opEquiv (α:=PGL(Fin 3,k))).symm,
    Nat.card_eq_fintype_card (α:=k)]
  exact_mod_cast he

private theorem orbit_bound (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0) (p : k × k) :
    16 * Nat.card (orbit p) + Nat.card {z : kˣ × kˣ // param z = p} * Nat.card (G k)
      ≤ 16 * Nat.card (G k) := by
  let : Finite (G k) := finite_group
  have he : Nat.card (orbit p) * Nat.card (Stab p.1 p.2) = Nat.card (G k) :=
    (Nat.card_prod _ _).symm.trans
      (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (G k) (sectionModel p.1 p.2)))
  by_cases hp : ∃ z, param z = p
  · obtain ⟨z,hz⟩ := hp
    have : Nontrivial (Stab p.1 p.2) := hz ▸ param_collision h₂ h₃ z
    have hcard : 2 ≤ Nat.card (Stab p.1 p.2) := by
      let := Fintype.ofFinite (Stab p.1 p.2)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have h := (Nat.mul_le_mul_left _ hcard).trans_eq he
    have hb := Nat.mul_le_mul_right (Nat.card (G k)) (param_fiber h₂ h₃ p)
    omega
  · have : IsEmpty {z : kˣ × kˣ // param z = p} := ⟨fun z => hp ⟨z.val,z.property⟩⟩
    have h := (Nat.mul_le_mul_left _ (show 1 ≤ Nat.card (Stab p.1 p.2) from Nat.card_pos)).trans_eq he
    rw [Nat.card_of_isEmpty (α := {z : kˣ × kˣ // param z = p}),zero_mul,add_zero]
    omega

private theorem finite_orbit (p : k × k) : Finite (orbit p) := by
  let : Finite (G k) := finite_group
  exact Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (G k)
    (sectionModel p.1 p.2)).symm

private def sections (k : Type) [Field k] : Set (Fin 10 → k) :=
  {x | (TernaryCubic.ofCoordinates x).SectionEquivalent}

private theorem sections_cover (k : Type) [Field k] [Finite k] :
    (sections k).ncard ≤ Nat.card (Σ p : k × k, ↥(orbit p)) := by
  let : ∀ p : k × k, Finite (orbit p) := finite_orbit
  have h (x : sections k) : ∃ a : Σ p : k × k, ↥(orbit p), a.2.val.coordinates = x.val := by
    obtain ⟨g,A,B,h⟩ := x.property
    obtain ⟨s,hs⟩ := cubicSection_sign A B
    have hg : op (ProjGenLinGroup.mk (g*s)) • TernaryCubic.ofCoordinates x.val =
        sectionModel A B := by
      rw [cubicProjective_smul_mk,Units.val_mul,←TernaryCubic.transform_mul,h,hs]
    refine ⟨⟨(A,B),⟨TernaryCubic.ofCoordinates x.val,?_⟩⟩,TernaryCubic.coordinates_ofCoordinates _⟩
    exact MulAction.mem_orbit_iff.mpr ⟨(op (ProjGenLinGroup.mk (g*s)))⁻¹,
      (inv_smul_eq_iff.mpr hg.symm)⟩
  choose a ha using h
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective a (fun x y he => Subtype.ext
    ((ha x).symm.trans ((congrArg (fun b => b.2.val.coordinates) he).trans (ha y))))

private theorem sections_bound (k : Type) [Field k] [Finite k] (h₂ : (2:k) ≠ 0)
    (h₃ : (3:k) ≠ 0) (hq : 768 ≤ Nat.card k) :
    32 * (sections k).ncard ≤ 31 * (Nat.card k)^10 := by
  let := Fintype.ofFinite k
  let : ∀ p : k × k, Finite (orbit p) := finite_orbit
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => orbit_bound h₂ h₃ p)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Nat.card_sigma,
    ←Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv (@param k _)),
    Nat.card_prod,Nat.card_units,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ←Nat.card_eq_fintype_card,Nat.card_prod] at h
  have ha : Nat.card k ^ 2 ≤ 2*((Nat.card k-1)*(Nat.card k-1)) := by
    have he : Nat.card k = Nat.card k-1+1 := by omega
    nlinarith
  have hb := Nat.mul_le_mul_right (Nat.card (G k)) ha
  calc
    _ ≤ 32 * Nat.card (Σ p : k × k, ↥(orbit p)) := Nat.mul_le_mul_left 32 (sections_cover k)
    _ ≤ 31 * (Nat.card k ^ 2 * Nat.card (G k)) := by
      ring_nf at h hb ⊢
      omega
    _ ≤ 31 * (Nat.card k ^ 2 * Nat.card k ^ 8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (group_bound k))
    _ = _ := by ring

private theorem singular_bound (k : Type) [Field k] [Finite k]
    (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0) :
    {x : Fin 10 → k | ternaryCubicDeltaStarData.eval x = 0}.ncard ≤ 12 * (Nat.card k)^9 := by
  let := Fintype.ofFinite k
  let P := ternaryCubicDeltaStarData.poly k
  have hn : P ≠ 0 := by
    intro h
    have he : ternaryCubicDeltaStarData.eval (ternaryCubicWeierstrass (1:k) 0) = 0 := by
      change MvPolynomial.eval _ P = 0
      rw [h,map_zero]
    rw [ternaryCubicDeltaStar_Weierstrass,show (6:k) = 2*3 by ring,
      show (16:k) = 2^4 by ring,show (4:k) = 2^2 by ring,
      zero_pow (by decide : 2≠0),mul_zero,add_zero] at he
    exact mul_ne_zero (pow_ne_zero 12 (mul_ne_zero h₂ h₃))
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h₂))
        (mul_ne_zero (pow_ne_zero 2 h₂) (pow_ne_zero 3 one_ne_zero))) he
  have h := mvPolynomial_zero_grid_count (by decide : 0<10) P hn Finset.univ
    Finset.univ_nonempty
  rw [Set.ncard_eq_toFinset_card,Nat.card_eq_fintype_card]
  refine le_trans ?_ (h.trans ?_)
  · apply Finset.card_le_card
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => Finset.mem_univ _),hx⟩
  · rw [Finset.card_univ]
    exact Nat.mul_le_mul_right _ ternaryCubicDeltaStarData.poly_homogeneous.totalDegree_le

/-- At every residue field of characteristic prime to 6 and size at least 768,
at least 1/64 of the cubic coefficient vectors are smooth and have no section. -/
theorem residueCandidates_bound (k : Type) [Field k] [Finite k]
    (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0) (hq : 768 ≤ Nat.card k) :
    64 * (residueCandidates k).ncard ≤ 63 * (Nat.card k)^10 := by
  have h : (residueCandidates k).ncard ≤ 12 * (Nat.card k)^9 + (sections k).ncard :=
    (Set.ncard_union_le {x : Fin 10 → k | ternaryCubicDeltaStarData.eval x = 0}
      (sections k)).trans (Nat.add_le_add (singular_bound k h₂ h₃) le_rfl)
  have he := sections_bound k h₂ h₃ hq
  have hm := Nat.mul_le_mul_right ((Nat.card k)^9) hq
  rw [←pow_succ',show (9:ℕ)+1=10 by decide] at hm
  omega

open NumberField HomogeneousDiscriminant CubicPoint
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "ι" => Subring.subtype (ValuationSubring.toSubring (LocalIntegers v))
local notation "r" => IsLocalRing.residue (LocalIntegers v)

private theorem integral_transform_reduction (a b : Fin 10 → O)
    (g : Matrix (Fin 3) (Fin 3) F) (hg : localGL v g)
    (he : (TernaryCubic.ofCoordinates (ι ∘ a)).transform g =
      TernaryCubic.ofCoordinates (ι ∘ b)) :
    ∃ U : GL (Fin 3) (LocalResidue v),
      (TernaryCubic.ofCoordinates (r ∘ a)).transform U.val =
        TernaryCubic.ofCoordinates (r ∘ b) := by
  let M := localGL_lift v g hg
  have h (i : Fin 10) : (cubicActionMatrix M *ᵥ a) i = M.det * b i := by
    apply Subtype.ext
    change ι ((cubicActionMatrix M *ᵥ a) i) = ι (M.det * b i)
    have h₀ := congrArg (fun x => TernaryCubic.coordinates x i) he
    rw [CubicSiegel.transform_coordinates,TernaryCubic.coordinates_ofCoordinates,
      TernaryCubic.coordinates_ofCoordinates] at h₀
    have h₁ := (ι).map_mulVec (cubicActionMatrix M) a i
    rw [cubicActionMatrix_map] at h₁
    rw [h₁,map_mul,(ι).map_det]
    exact (inv_mul_eq_iff_eq_mul₀ (localGL_det_ne_zero v hg)).mp h₀
  let U := GeneralLinearGroup.map r (GeneralLinearGroup.mk'' M (localGL_lift_det_unit v g hg))
  refine ⟨U,Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates ?_⟩
  funext i
  rw [CubicSiegel.transform_coordinates,TernaryCubic.coordinates_ofCoordinates,
    TernaryCubic.coordinates_ofCoordinates,inv_mul_eq_iff_eq_mul₀ U.det_ne_zero]
  have h₁ := (r).map_mulVec (cubicActionMatrix M) a i
  rw [cubicActionMatrix_map] at h₁
  exact h₁.symm.trans ((congrArg r (h i)).trans (by rw [map_mul,(r).map_det]; rfl))

private theorem section_integral (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (hf : f.IsLocalIntegral v)
    (g : GL (Fin 3) F) (A B : F)
    (he : f.transform g.val = TernaryCubic.ofCoordinates (ternaryCubicWeierstrass A B))
    (h₆ : (6:LocalResidue v) ≠ 0) :
    ∃ a b : O, ι a = A ∧ ι b = B := by
  obtain ⟨s,hs⟩ := cubicSection_sign A B
  have hi := ternaryCubicTransform_invariants v hInv f (g*s).val (g*s).det_ne_zero
  rw [Units.val_mul,←TernaryCubic.transform_mul,he,hs,TernaryCubic.coordinates_ofCoordinates,
    (cubicSection_invariant_values _ _).1,(cubicSection_invariant_values _ _).2] at hi
  let x := f.localIntegralCoeffs v hf
  have hu : IsUnit (6:O) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (by rw [map_ofNat]; exact h₆)
  have hA : IsUnit (1296:O) := by rw [show (1296:O) = (6:O)^4 by ring]; exact hu.pow 4
  have hB : IsUnit (46656:O) := by rw [show (46656:O) = (6:O)^6 by ring]; exact hu.pow 6
  obtain ⟨a,ha⟩ : (1296:O) ∣ ternaryCubicExplicitInvariantPair.evalA x := hA.dvd
  obtain ⟨b,hb⟩ : (46656:O) ∣ ternaryCubicExplicitInvariantPair.evalB x := hB.dvd
  refine ⟨a,b,?_,?_⟩
  · have h := congrArg ι ha
    rw [map_mul,map_ofNat,ternaryCubicExplicitInvariantPair.evalA_map] at h
    exact mul_left_cancel₀ (by norm_num : (1296:F) ≠ 0) (h.symm.trans hi.1.symm)
  · have h := congrArg ι hb
    rw [map_mul,map_ofNat,ternaryCubicExplicitInvariantPair.evalB_map] at h
    exact mul_left_cancel₀ (by norm_num : (46656:F) ≠ 0) (h.symm.trans hi.2.symm)

open IsDedekindDomain HeightOneSpectrum

private theorem local_reduction (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (hf : f.IsLocalIntegral v) (hs : f.SectionEquivalent) :
    (r ∘ (f.localIntegralCoeffs v hf)) ∈ residueCandidates (LocalResidue v) := by
  let x := f.localIntegralCoeffs v hf
  by_cases h : ternaryCubicDeltaStarData.eval (r ∘ x) = 0
  · exact Or.inl h
  right
  rw [ternaryCubicDeltaStar_eval] at h
  have h₆ : (6:LocalResidue v) ≠ 0 := by
    intro hz
    exact (mul_ne_zero_iff.mp h).1 (by
      rw [show (-157464:LocalResidue v) = 6*(-26244) by ring,hz,zero_mul])
  have hu : IsUnit (ternaryCubicDiscriminant x) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [ternaryCubicDiscriminant_map]
    exact (mul_ne_zero_iff.mp h).2
  have hd : f.discriminant v ≠ 0 := by
    rw [←f.localIntegralDiscriminant_map v hf]
    exact fun hz => hu.ne_zero (Subtype.ext hz)
  have hν : localNatOrder v (ternaryCubicDiscriminant x) = 0 := by
    have hv := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
    change localValuation v (↑(ternaryCubicDiscriminant x):F) = 1 at hv
    rw [localNatOrder_val v _ hu.ne_zero,residueThreshold,← WithZero.exp_zero,
      WithZero.exp_injective.eq_iff] at hv
    omega
  obtain ⟨g,A,B,he⟩ := hs
  obtain ⟨a,b,rfl,rfl⟩ := section_integral v hInv f hf g A B he h₆
  let y := ternaryCubicWeierstrass a b
  have hy : f.transform g.val = TernaryCubic.ofCoordinates (ι ∘ y) := by
    rw [he]
    congr 1
    funext i
    fin_cases i <;> simp [y,ternaryCubicWeierstrass]
  have hg : (f.transform g.val).IsLocalIntegral v := by
    intro i
    rw [hy,TernaryCubic.coordinates_ofCoordinates]
    exact (y i).property
  let u : admissibleCubicCosets v f := ⟨Quotient.mk _ 1,1,by simp,
    by rwa [TernaryCubic.transform_one],rfl⟩
  let w : admissibleCubicCosets v f := ⟨Quotient.mk _ g.val,g.val,g.det_ne_zero,hg,rfl⟩
  have hu₁ := (Nat.card_eq_one_iff_unique.mp (admissibleCubicCosets_good_card v hInv f hf hd hν)).1
  have hrel : localProjectiveMatrixRel v 1 g.val :=
    Quotient.exact (congrArg Subtype.val (hu₁.elim u w))
  obtain ⟨z,hz,V,hV,hgV⟩ := hrel
  rw [← Matrix.smul_mul] at hgV
  rw [hgV,←TernaryCubic.transform_mul,TernaryCubic.transform_scalar _ _ hz] at hy
  obtain ⟨U,hU⟩ := integral_transform_reduction v x y V hV (by
    change (TernaryCubic.ofCoordinates f.coordinates).transform V = _
    rwa [TernaryCubic.ofCoordinates_coordinates])
  refine ⟨U,r a,r b,hU.trans ?_⟩
  congr 1
  funext i
  fin_cases i <;> simp [y,ternaryCubicWeierstrass]

private theorem baseChange_section {L M : Type} [Field L] [Field M] (φ : L →+* M)
    (f : TernaryCubic L) (hf : f.SectionEquivalent) :
    (CubicRational.baseChange φ f).SectionEquivalent := by
  obtain ⟨g,A,B,he⟩ := hf
  refine ⟨GeneralLinearGroup.map φ g,φ A,φ B,?_⟩
  change (TernaryCubic.ofCoordinates _).transform (g.val.map φ) = _
  rw [←CubicSiegel.map_transform,he,TernaryCubic.coordinates_ofCoordinates]
  congr 1
  funext i
  fin_cases i <;> simp [ternaryCubicWeierstrass]

/-- Nonzero coefficient scaling preserves the section orbit condition.
The short Weierstrass parameters scale with weights four and six. -/
theorem scale_section {L : Type} [Field L] (c : L) (hc : c ≠ 0)
    (f : TernaryCubic L) (hf : f.SectionEquivalent) : (f.scale c).SectionEquivalent := by
  obtain ⟨g,A,B,he⟩ := hf
  let d : Fin 3 → L := ![(c⁻¹)^2,(c⁻¹)^3,1]
  have hd : (diagonal d).det ≠ 0 := by simp [det_diagonal,Fin.prod_univ_three,d,hc]
  refine ⟨g * GeneralLinearGroup.mkOfDetNeZero (diagonal d) hd,c^4*A,c^6*B,?_⟩
  rw [Units.val_mul,←TernaryCubic.transform_mul,TernaryCubic.scale_transform,he]
  change ((TernaryCubic.ofCoordinates (ternaryCubicWeierstrass A B)).scale c).transform
    (diagonal d) = _
  apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
  have hs (h : TernaryCubic L) : (h.scale c).coordinates = fun i => c*h.coordinates i :=
    funext (TernaryCubic.scale_coordinates _ _)
  rw [cubicDiagonal_transform,hs,TernaryCubic.coordinates_ofCoordinates,
    TernaryCubic.coordinates_ofCoordinates,cubicDiagonalCoeffs_formula]
  funext i
  fin_cases i <;> simp [d,Fin.prod_univ_three,ternaryCubicWeierstrass] <;> field_simp

/-- The image of any integral representative of a rational section lies in
the specified residue set. The singular case is included at every prime. -/
theorem reduction_mem (hInv : FisherCubicDiscriminantInvariant v)
    (x : Fin 10 → 𝓞 K) (hx : (cubicIntegralModel x).SectionEquivalent) :
    (fun i => residueMap v (x i)) ∈ residueCandidates (LocalResidue v) := by
  have hf : (globalCubicLocalModel x v).SectionEquivalent := by
    rw [←cubicFiberAdelic]
    exact baseChange_section (algebraMap K F) _ hx
  have h := local_reduction v hInv _ (globalCubicLocalModel_integral x v) hf
  rw [globalCubicLocalModel_integralCoeffs] at h
  simp only [residueMap_eq_local]
  exact h

theorem cleared_reduction_mem (hInv : FisherCubicDiscriminantInvariant v)
    {q : CubicAdelicClass K} {S : Finset (FinitePrime K)} (c : CubicRecordClearing q S)
    (f : CubicBodyPoint q) (hf : f.val.SectionEquivalent) :
    (fun i => residueMap v (c.point f i)) ∈ residueCandidates (LocalResidue v) := by
  apply reduction_mem v hInv
  rw [c.model]
  exact scale_section _ c.hd _ hf

end SelmerRank.CubicSectionSaving
