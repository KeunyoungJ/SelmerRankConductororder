import SelmerRank.HigherPfaffianTateTranslation

/-! The determinant kernel and the Tate translation over a residue
field. The form identity is polynomial, including in positive characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
noncomputable section
open Matrix MulAction
open scoped Classical MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel PfaffianWeilGroup WeilPairAction
variable {F : Type} [Field F]

def five_residue (h₂ : (2:F) ≠ 0) : Chart F (Kernel F) (GroupFive F) 5 5 2 50 where
  pos := by decide
  dim := by decide
  span := ⟨⟨fun x => x.val.2.val,rfl⟩,fun _ _ => rfl⟩
  quad := ⟨⟨fun x => x.val.1.val,rfl⟩,fun _ _ => rfl⟩
  ext _ _ hg hh := Subtype.ext (Prod.ext (Units.ext hh) (Units.ext hg))
  character x := by
    have he : x.val.1.val.det ^ 2 * x.val.2.val.det = 1 := congrArg Units.val x.property
    change x.val.2.val.det * x.val.1.val.det ^ 2 = 1
    rw [mul_comm,he]
  lift g h hd := by
    obtain ⟨hg,hh⟩ := mul_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
    have hh' : h.det ≠ 0 := (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp hh
    refine ⟨⟨(GeneralLinearGroup.mkOfDetNeZero h hh',GeneralLinearGroup.mkOfDetNeZero g hg),?_⟩,
      rfl,rfl⟩
    apply Units.ext
    change h.det ^ 2 * g.det = 1
    rw [mul_comm,hd]
  project := project
  onto := project_surjective
  center := central
  kernel := project_ker
  central_span := scalar_neg_two F
  central_quad := scalar_one F
  transform := pfaffianVectorTransform
  transform_one := pfaffianVectorTransform_one
  transform_mul := pfaffianVectorTransform_mul_two_ne_zero h₂
  transform_center := pfaffianVectorTransform_central

theorem residue_form_transform (h₂ : (2:F) ≠ 0) (x : Fin 50 → F) (g h : Mat 5 F)
    (u : Fin 5 → F) : pfaffianForm (pfaffianVectorTransform x g h) u =
      h.transpose * pfaffianForm x (g *ᵥ u) * h := by
  have he : pfaffianCoordinateModel (pfaffianVectorTransform x g h) =
      (pfaffianCoordinateModel x).transform h g.transpose :=
    Subtype.ext (pfaffianVectorTransform_tensor_two_ne_zero h₂ x g h)
  rw [pfaffianForm,he,HigherLocalModels.eval_span]
  rfl

theorem residue_form_lift (h₂ : (2:F) ≠ 0) (x y : Fin 50 → F) (G H : Mat 5 F) (ω : F)
    (hω : ω ≠ 0) (hd : G.det * H.det^2 = ω^5)
    (h : ∀ u, H.transpose * pfaffianForm y (G *ᵥ u) * H = ω • pfaffianForm x u) :
    ∃ a : Kernel F, (five_residue h₂).act (project a) x = y ∧ a.val.2.val = ω⁻¹ • G := by
  have hdet : (ω⁻¹ • G).det * H.det^2 = 1 := by
    rw [det_smul,Fintype.card_fin,mul_assoc,hd,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hω)]
  obtain ⟨a,ha,hb⟩ := (five_residue h₂).lift _ H hdet
  have e : pfaffianVectorTransform y a.val.2.val a.val.1.val = x := by
    apply pfaffian_form_injective
    funext u
    rw [residue_form_transform h₂,show a.val.2.val = _ from ha,show a.val.1.val = _ from hb,
      Matrix.smul_mulVec,pfaffian_form_smul,Matrix.mul_smul,Matrix.smul_mul,h,inv_smul_smul₀ hω]
  let := (five_residue h₂).action
  have e' : (project a)⁻¹ • y = x := ((five_residue h₂).act_project a y).trans e
  exact ⟨a,(inv_smul_eq_iff.mp e').symm,ha⟩

theorem residue_tate_change (A B p q m u j t : F) (h : q^2=p^3+A*p+B) (hm : 2*m*q=3*p^2+A)
    (hk : m^2-3*p=t*u^2) (hj : 2*m=j*u) (hq : 2*q= -t*u^3) (x : Fin 5 → F) :
    let H := tateBasis p q m u
    H.transpose * pfaffianForm (SectionKernel.pfaffianSection A B) (tateShift p q m u *ᵥ x) * H =
      u^7 • tateForm j t x := by
  dsimp only
  rw [tate_section]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [tateBasis,tateShift,tateForm,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;> ring_nf
  · linear_combination (u*x 0)*h + (u^3*x 1)*hm + (u^4*x 2)*hq + (u^5*x 3)*hk + (u^6*x 4)*hj
  · symm
    linear_combination (u*x 0)*h + (u^3*x 1)*hm + (u^4*x 2)*hq + (u^5*x 3)*hk + (u^6*x 4)*hj

theorem residue_tate_lift (h₂ : (2:F) ≠ 0) (A B p q m u t : F)
    (hu : u ≠ 0) (ht : t ≠ 0) (h : q^2=p^3+A*p+B) (hm : 2*m*q=3*p^2+A)
    (hk : m^2-3*p=t*u^2) (hj : 2*m=(1-t)*u) (hq : 2*q= -t*u^3) :
    let S := tateShift p q m u
    let x := SectionKernel.pfaffianSection A B
    ∃ a : PfaffianWeilGroup.Kernel F, (five_residue h₂).act (project a) x = x ∧
      a.val.2.val = (-t^6)⁻¹ • (S * tateSpan t * S⁻¹) := by
  let S := tateShift p q m u
  let J := tateBasis p q m u
  let x := SectionKernel.pfaffianSection A B
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr ((tate_shift_det p q m u).1.trans_ne (pow_ne_zero _ hu))
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr ((tate_shift_det p q m u).2.trans_ne (pow_ne_zero _ hu))
  have hc : u^7 ≠ 0 := pow_ne_zero _ hu
  have hd : (S * tateSpan t * S⁻¹).det * (J * tateQuad t * J⁻¹).det^2 = (-t^6)^5 := by
    simp only [S,J,det_mul,det_nonsing_inv,Ring.inverse_eq_inv,(tate_shift_det p q m u).1,
      (tate_shift_det p q m u).2,(tate_translation_det t).1,(tate_translation_det t).2]
    field_simp
  refine residue_form_lift h₂ x x _ _ _ (neg_ne_zero.mpr (pow_ne_zero _ ht)) hd fun z => ?_
  have htate := residue_tate_change A B p q m u (1-t) t h hm hk hj hq
  have he := tate_conjugate (pfaffianForm x) (pfaffianForm x) (tateForm (1-t) t)
    (tateForm (1-t) t) S S J J _ _ _ _ _ hS hJ hc htate htate
    (tate_translation_form t) z
  rw [mul_div_cancel_left₀ _ hc] at he
  exact he


def five_m (z : Fˣ × Fˣ) : F := (1-z.2.val)*z.1.val/2
def five_q (z : Fˣ × Fˣ) : F := -z.2.val*z.1.val^3/2
def five_p (z : Fˣ × Fˣ) : F := (five_m z ^ 2-z.2.val*z.1.val^2)/3

def five_param (z : Fˣ × Fˣ) : F × F :=
  let a := 2*five_m z*five_q z-3*five_p z^2
  (a,five_q z^2-five_p z^3-a*five_p z)

theorem five_equations (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (z : Fˣ × Fˣ) :
    let a := (five_param z).1
    let b := (five_param z).2
    let p := five_p z
    let q := five_q z
    let m := five_m z
    let t := z.2.val
    let u := z.1.val
    q^2=p^3+a*p+b ∧ 2*m*q=3*p^2+a ∧ m^2-3*p=t*u^2 ∧
      2*m=(1-t)*u ∧ 2*q= -t*u^3 := by
  dsimp only [five_param,five_p,five_q,five_m]
  refine ⟨by ring,by ring,?_,?_,?_⟩ <;> field_simp
  ring

theorem five_collision (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (z : Fˣ × Fˣ) :
    let C := five_residue h₂
    let x := SectionKernel.pfaffianSection (five_param z).1 (five_param z).2
    ∃ g : GroupFive F, C.act g x = x ∧ g ≠ 1 := by
  obtain ⟨h,hm,hk,hj,hq⟩ := five_equations h₂ h₃ z
  let u := z.1.val
  let t := z.2.val
  let S := tateShift (five_p z) (five_q z) (five_m z) u
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr
    ((tate_shift_det _ _ _ _).1.trans_ne (pow_ne_zero _ z.1.ne_zero))
  obtain ⟨a,ha,hg⟩ := residue_tate_lift h₂ _ _ _ _ _ u t z.1.ne_zero z.2.ne_zero h hm hk hj hq
  refine ⟨project a,ha,fun he => ?_⟩
  have ha' : a ∈ (project (F:=F)).ker := MonoidHom.mem_ker.mpr he
  rw [project_ker] at ha'
  obtain ⟨r,rfl⟩ := ha'
  have H : (central r).val.2.val * S = (-t^6)⁻¹ • (S*tateSpan t) := by
    rw [hg,Matrix.smul_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hS,mul_one]
  rw [show (central r).val.2.val = _ from (five_residue h₂).central_span r,Matrix.smul_mul,one_mul] at H
  have hh := congrArg (fun M : Mat 5 F => M 0 4) H
  have hn : t ≠ 0 := z.2.ne_zero
  simp [S,tateShift,tateSpan,hn] at hh

theorem five_root (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (z : Fˣ × Fˣ) :
    torsionF5 (five_param z).1 (five_param z).2 (five_p z) = 0 := by
  obtain ⟨h,hm,hk,hj,hq⟩ := five_equations h₂ h₃ z
  let d := z.2.val*z.1.val^2
  have h3 : torsionF3 (five_param z).1 (five_param z).2 (five_p z) = -4*five_q z^2*d := by
    unfold torsionF3 d
    linear_combination -12*five_p z*h + (2*five_m z*five_q z+3*five_p z^2+(five_param z).1)*hm -
      4*five_q z^2*hk
  have hd : d^3 = 4*five_q z*(five_m z*d+five_q z) := by
    unfold d
    linear_combination (z.2.val^2*z.1.val^3-2*five_q z)*hq - 2*five_q z*(z.2.val*z.1.val^2)*hj
  rw [torsionF5_rewrite,show torsionF2 _ _ _ = five_q z^2 from h.symm,h3,←hm]
  linear_combination (64*five_q z^6)*hd


theorem five_param_inj (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (x y : Fˣ × Fˣ) (h : five_param x = five_param y)
    (hp : five_p x = five_p y) (hq : five_q x = five_q y) : x = y := by
  obtain ⟨_,hm,hk,hj,hu⟩ := five_equations h₂ h₃ x
  obtain ⟨_,hm',hk',_,hu'⟩ := five_equations h₂ h₃ y
  have hn : five_q y ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr y.2.ne_zero)
    (pow_ne_zero _ y.1.ne_zero)) h₂
  rw [h,hp,hq] at hm
  have hM := mul_left_cancel₀ h₂ (mul_right_cancel₀ hn (hm.trans hm'.symm))
  rw [hM,hp] at hk
  have hD := hk.symm.trans hk'
  have hd : x.2.val*x.1.val^2 ≠ 0 := mul_ne_zero x.2.ne_zero (pow_ne_zero _ x.1.ne_zero)
  have hU : x.1.val = y.1.val := by
    apply mul_left_cancel₀ hd
    rw [hq] at hu
    linear_combination hu - hu' - y.1.val*hD
  rw [hU] at hD
  exact Prod.ext (Units.ext hU) (Units.ext (mul_right_cancel₀ (pow_ne_zero _ y.1.ne_zero) hD))


open Polynomial in
theorem five_param_fiber [Finite F] (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0)
    (p : F × F) : Nat.card {z : Fˣ × Fˣ // five_param z = p} ≤ 24 := by
  let g := torsionF5 (C p.1) (C p.2) (X:F[X])
  have hd : g.natDegree ≤ 12 := by unfold g torsionF5 torsionF3 torsionF2; compute_degree!
  have hc : g.coeff 12 = 5 := by unfold g torsionF5 torsionF3 torsionF2; compute_degree!
  have hn : g ≠ 0 := by intro he; rw [he,coeff_zero] at hc; exact h₅ hc.symm
  let I := {z : Fˣ × Fˣ // five_param z = p}
  let : Fintype I := Fintype.ofFinite _
  let f : I → F := fun x => five_p x.val
  have hf (x : I) (_ : x ∈ Finset.univ) : f x ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    have h := five_root h₂ h₃ x.val
    rw [x.property] at h
    simpa only [g,f,torsionF5,torsionF2,torsionF3,eval_add,eval_sub,eval_mul,
      eval_pow,eval_C,eval_X,eval_ofNat] using h
  have hs := Finset.card_le_mul_card_image_of_maps_to hf 2 (by
    intro v _
    let Q : F[X] := X^2 - C (torsionF2 p.1 p.2 v)
    have hn' : Q ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
    calc
      _ ≤ Q.roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun x : I => five_q x.val)
        · intro x hx
          have he := (five_equations h₂ h₃ x.val).1
          rw [x.property,show five_p x.val = v from (Finset.mem_filter.mp hx).2] at he
          change five_q x.val ∈ Q.roots.toFinset
          rw [Multiset.mem_toFinset,mem_roots hn',IsRoot.def]
          simp only [Q,eval_sub,eval_pow,eval_C,eval_X,he,torsionF2,sub_self]
        · intro x hx y hy he
          exact Subtype.ext (five_param_inj h₂ h₃ _ _ (x.property.trans y.property.symm)
            ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he)
      _ ≤ 2 := (Multiset.toFinset_card_le _).trans (card_roots_X_pow_sub_C (by decide) _))
  rw [Finset.card_univ,←Nat.card_eq_fintype_card] at hs
  exact hs.trans (Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans
    ((card_roots' g).trans hd)))


variable [Finite F]

def fiveOrbit (h₂ : (2:F) ≠ 0) (p : F × F) : Set (Fin 50 → F) :=
  Set.range (fun g => (five_residue h₂).act g (SectionKernel.pfaffianSection p.1 p.2))

theorem five_group_bound : Nat.card (GroupFive F) ≤ (Nat.card F)^48 := by
  let := Fintype.ofFinite F
  have hq : 1 < (Nat.card F:ℝ) := by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card
  have h := (local_factor (F:=F)).trans_le (representationGoodFactor_le_one hq 5)
  rw [div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem five_orbit_bound (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0)
    (p : F × F) :
    48 * Nat.card (fiveOrbit h₂ p) + Nat.card {z : Fˣ × Fˣ // five_param z = p} * Nat.card (GroupFive F)
      ≤ 48 * Nat.card (GroupFive F) := by
  let := (five_residue h₂).action
  let x := SectionKernel.pfaffianSection p.1 p.2
  let H := stabilizer (GroupFive F) x
  have he : Nat.card (fiveOrbit h₂ p) * Nat.card H = Nat.card (GroupFive F) :=
    (Nat.card_prod _ _).symm.trans (Nat.card_congr (orbitProdStabilizerEquivGroup (GroupFive F) x))
  by_cases hp : ∃ z, five_param z = p
  · obtain ⟨z,hz⟩ := hp
    obtain ⟨g,hg,hn⟩ := five_collision h₂ h₃ z
    rw [hz] at hg
    have hcard : 2 ≤ Nat.card H := by
      have : Nontrivial H := ⟨⟨⟨g,hg⟩,1,fun h => hn (congrArg Subtype.val h)⟩⟩
      let := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have h := (Nat.mul_le_mul_left _ hcard).trans_eq he
    have hb := Nat.mul_le_mul_right (Nat.card (GroupFive F)) (five_param_fiber h₂ h₃ h₅ p)
    omega
  · have : IsEmpty {z : Fˣ × Fˣ // five_param z = p} := ⟨fun z => hp ⟨z.val,z.property⟩⟩
    have h := (Nat.mul_le_mul_left _ (show 1 ≤ Nat.card H from Nat.card_pos)).trans_eq he
    rw [Nat.card_of_isEmpty (α := {z : Fˣ × Fˣ // five_param z = p}),zero_mul,add_zero]
    exact Nat.mul_le_mul_left _ (by simpa using h)

def fiveSections (h₂ : (2:F) ≠ 0) : Set (Fin 50 → F) :=
  {x | ∃ p : F × F, x ∈ fiveOrbit h₂ p}

theorem five_sections_bound (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0)
    (hq : 20000 ≤ Nat.card F) : 768*(fiveSections h₂).ncard ≤ 753*(Nat.card F)^50 := by
  let := Fintype.ofFinite F
  let : ∀ p : F × F, Finite (fiveOrbit h₂ p) := fun _ => inferInstance
  have hcover : (fiveSections h₂).ncard ≤ Nat.card (Σ p : F × F, ↥(fiveOrbit h₂ p)) := by
    have h (x : fiveSections h₂) : ∃ a : Σ p : F × F, ↥(fiveOrbit h₂ p), a.2.val = x.val :=
      ⟨⟨x.property.choose,⟨x.val,x.property.choose_spec⟩⟩,rfl⟩
    choose a ha using h
    rw [←Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective a (fun x y he => Subtype.ext
      ((ha x).symm.trans ((congrArg (fun b => b.2.val) he).trans (ha y))))
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => five_orbit_bound h₂ h₃ h₅ p)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Nat.card_sigma,
    ←Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv (@five_param F _)),
    Nat.card_prod,Nat.card_units,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ←Nat.card_eq_fintype_card,Nat.card_prod] at h
  have ha : 15*Nat.card F ^ 2 ≤ 16*((Nat.card F-1)*(Nat.card F-1)) := by
    have he : Nat.card F = Nat.card F-1+1 := by omega
    nlinarith
  have hb := Nat.mul_le_mul_right (Nat.card (GroupFive F)) ha
  calc
    _ ≤ 768 * Nat.card (Σ p : F × F, ↥(fiveOrbit h₂ p)) := Nat.mul_le_mul_left _ hcover
    _ ≤ 753 * (Nat.card F ^ 2 * Nat.card (GroupFive F)) := by
      ring_nf at h hb ⊢
      omega
    _ ≤ 753 * (Nat.card F ^ 2 * Nat.card F ^ 48) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ five_group_bound)
    _ = _ := by ring


theorem five_singular_bound (h₂ : (2:F) ≠ 0) :
    {x : Fin 50 → F | pfaffianDiscriminant x = 0}.ncard ≤ 60*(Nat.card F)^49 := by
  let := Fintype.ofFinite F
  let P := pfaffianDiscriminantPolynomial.map (Int.castRingHom F)
  have hn : P ≠ 0 := by
    intro h
    have he : MvPolynomial.eval (SectionKernel.pfaffianSection (1:F) 0) P = 0 := by rw [h,map_zero]
    unfold P at he
    rw [pfaffianDiscriminantPolynomial_eval,pfaffianSection_discriminant,
      show (-512:F) = -(2^9) by ring,show (4:F) = 2^2 by ring,one_pow,zero_pow (by decide : 2≠0),
      mul_zero,add_zero,mul_one] at he
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h₂)) (pow_ne_zero _ h₂) he
  have h := mvPolynomial_zero_grid_count (by decide : 0<50) P hn Finset.univ Finset.univ_nonempty
  rw [Set.ncard_eq_toFinset_card,Nat.card_eq_fintype_card]
  refine le_trans ?_ (h.trans ?_)
  · apply Finset.card_le_card
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => Finset.mem_univ _),
      (pfaffianDiscriminantPolynomial_eval x).trans hx⟩
  · rw [Finset.card_univ]
    exact Nat.mul_le_mul_right _ ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans
      pfaffianDiscriminantPolynomial_homogeneous.totalDegree_le)

def fiveCandidates (h₂ : (2:F) ≠ 0) :=
  {x : Fin 50 → F | pfaffianDiscriminant x = 0} ∪ fiveSections h₂

theorem five_candidates_bound (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0)
    (hq : 20000 ≤ Nat.card F) : 64*(fiveCandidates h₂).ncard ≤ 63*(Nat.card F)^50 := by
  have h := (Set.ncard_union_le {x : Fin 50 → F | pfaffianDiscriminant x = 0}
    (fiveSections h₂)).trans (Nat.add_le_add (five_singular_bound h₂) le_rfl)
  have he := five_sections_bound h₂ h₃ h₅ hq
  have hm := Nat.mul_le_mul_right ((Nat.card F)^49) hq
  rw [←pow_succ',show (49:ℕ)+1=50 by decide] at hm
  unfold fiveCandidates
  omega

end SelmerRank.HigherRecord
