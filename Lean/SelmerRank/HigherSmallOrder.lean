import SelmerRank.HigherPencilWitness
import SelmerRank.HigherQuadricGalois
import SelmerRank.HigherPfaffianGalois
import SelmerRank.SmallOrderTorsor
import SelmerRank.HigherArchScale

/-! Nonexact Selmer classes produce a rational pencil root in degree
four and a rational section orbit in degree five. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized
variable {K : Type} [Field K] [NumberField K] (p : Pair K)
local notation "L" => AlgebraicClosure K

theorem small_order_four (a : SelmerClasses (shortCurve p) 4) (ha : addOrderOf a ≠ 4) :
    2 • a = 0 := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero (selmer_level_kills a)
  have hpos : 0 < addOrderOf a := Nat.pos_of_dvd_of_pos hd (by decide)
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  interval_cases h : addOrderOf a <;> norm_num [h] at *

theorem small_order_five (a : SelmerClasses (shortCurve p) 5) (ha : addOrderOf a ≠ 5) :
    a = 0 := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero (selmer_level_kills a)
  have h := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_right ha
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf a ∣ 1 by rw [h])

theorem small_order_root (f : BinaryQuartic K)
    (r : ProjectiveLinePoint L) (hr : r ∈ (f.map (algebraMap K L)).projectiveRoots)
    (h : ∀ σ : GaloisAut K, projectiveLineGaloisMap σ r = r) :
    (f.projectiveRoots).Nonempty := by
  rcases projectivePoint_eq_infinity_or_affine r with hInf|⟨x,hx⟩
  · rw [hInf,BinaryQuartic.mem_projectiveRoots_infinity] at hr
    exact ⟨projectiveInfinity K,BinaryQuartic.mem_projectiveRoots_infinity _ |>.mpr
      ((algebraMap K L).injective (hr.trans (map_zero _).symm))⟩
  rw [hx,BinaryQuartic.mem_projectiveRoots_affine] at hr
  have hx' : ∀ σ : GaloisAut K, σ x = x := by
    intro σ
    apply projectiveAffine_injective
    rw [←projectiveLineGaloisMap_affine,←hx,h]
  obtain ⟨z,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx'
  refine ⟨projectiveAffine z,(BinaryQuartic.mem_projectiveRoots_affine f z).mpr ?_⟩
  apply (algebraMap K L).injective
  simpa [BinaryQuartic.eval,BinaryQuartic.map] using hr


section Four
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

theorem small_pencil (a : SelmerClasses (shortCurve p) 4) (ha : addOrderOf a ≠ 4)
    (hn : ¬ rationalTorsionException 4 (pairClass p))
    (r : TorsionCocycle (shortCurve p) 4) (hr : cocycleClass r = a.val)
    (x : Fin 20 → K) (t : GroupFour L) (ht : Transporter (actualTranslationFour (shortCurve p)) r x t) :
    (resolvent x).projectiveRoots.Nonempty := by
  have h₂ : NoRationalTwoTorsion (shortCurve p) := by
    intro Q hQ
    apply pair_torsion 4 p hn
    rw [show (4:ℕ)=2*2 by decide,mul_nsmul,hQ,nsmul_zero]
  have hc : 2 • cocycleClass r = 0 := by
    rw [hr]
    exact congrArg Subtype.val (small_order_four p a ha)
  have he : cocycleClass (cocycleTwoOfFour r) = 0 := by
    apply levelRaise_two_four_injective h₂
    rw [cocycleTwoOfFour_raise,hc,map_zero]
  obtain ⟨P,hP⟩ := cocycleAction_fixed_of_zero _ he
  let D := actualTranslationFour (shortCurve p)
  have hD : D.v = sectionFour (pencilBase p) := rfl
  have hm : resolvent (t • sectionFour (pencilBase p)) = (resolvent x).map (algebraMap K L) := by
    rw [←hD,ht.1]
    change resolvent (algebraMap K L ∘ x) = _
    unfold resolvent
    rw [show algebraMap K L ∘ x = (fun i => algebraMap K L (x i)) from rfl,
      quadricCoordinates_map,quadricResolventQuartic_map]
  let Q := pencil_roots (pencilBase p) t (pencilBranch p D hD P)
  refine small_order_root _ Q.val (hm ▸ Q.property) (fun σ => ?_)
  have h := pencil_twist p D hD (fun _ => rfl) r t ht.2 σ P
  rw [hP] at h
  exact h.symm

end Four

section Five
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

theorem small_section (a : SelmerClasses (shortCurve p) 5) (ha : addOrderOf a ≠ 5)
    (r : TorsionCocycle (shortCurve p) 5) (hr : cocycleClass r = a.val)
    (x : Fin 50 → K) (t : GroupFive L) (ht : Transporter (actualTranslationFive (shortCurve p)) r x t) :
    x ∈ MulAction.orbit (GroupFive K) (sectionFive ![p.val.1,p.val.2]) := by
  let D := actualTranslationFive (shortCurve p)
  have hs : Transporter D 0 (sectionFive ![p.val.1,p.val.2]) 1 := by
    constructor
    · rw [one_smul]
      change SectionKernel.pfaffianSection (algebraMap K L p.val.1) (algebraMap K L p.val.2) =
        algebraMap K L ∘ SectionKernel.pfaffianSection p.val.1 p.val.2
      exact (pfaffianSection_map _ _ _).symm
    · intro σ
      rw [map_one,one_mul]
      exact (translation_one D).symm
  rw [small_order_five p a ha] at hr
  have he : cocycleClass (0 : TorsionCocycle (shortCurve p) 5) = cocycleClass r := hr.symm
  obtain ⟨Q,hQ,hrel⟩ := Quotient.exact he
  obtain ⟨g,hg,_⟩ := transporter_back D hs ht translation_base_injective
    (translation_five_fixed _ (pfaffianTranslations (shortCurve p))) ⟨Q,hQ⟩ hrel
  exact ⟨g,hg.1⟩

end Five


omit [NumberField K] in
theorem small_pencil_scale (y : Fin 20 → K) (u : K)
    (hy : (resolvent y).projectiveRoots.Nonempty) :
    (resolvent (u • y)).projectiveRoots.Nonempty := by
  have hq : quadricCoordinates (u • y) =
      (u • (quadricCoordinates y).1,u • (quadricCoordinates y).2) := by
    apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [quadricCoordinates]
  obtain ⟨r,hr⟩ := hy
  refine ⟨r,?_⟩
  rw [←r.mk_rep,BinaryQuartic.mem_projectiveRoots_mk] at hr ⊢
  unfold resolvent at hr ⊢
  rw [hq,quadricResolventQuartic_eval,quadricResolvent_scale,←quadricResolventQuartic_eval,hr,mul_zero]

section FiveScale
open PfaffianWeilGroup PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action

theorem small_section_scale (y : Fin 50 → K) (u : K) (hu : u ≠ 0)
    (hy : y ∈ MulAction.orbit (GroupFive K) (sectionFive ![p.val.1,p.val.2])) :
    u • y ∈ MulAction.orbit (GroupFive K) (sectionFive ![u^20*p.val.1,u^30*p.val.2]) := by
  obtain ⟨g,rfl⟩ := hy
  let C := WeilPairAction.five K
  obtain ⟨a,ha,hb⟩ := C.lift (Matrix.diagonal (fiveSpan u)) (Matrix.diagonal (fiveGram u)) (det_five u hu)
  have he : (C.project a)⁻¹ • sectionFive ![u^20*p.val.1,u^30*p.val.2] =
      u • sectionFive ![p.val.1,p.val.2] := by
    rw [show (C.project a)⁻¹ • _ = C.act (C.project a)⁻¹ _ from rfl,C.act_project,ha,hb,
      show C.transform = pfaffianVectorTransform from rfl,sectionFive,sectionFive,scale_five _ hu]
    simp [mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]
  refine ⟨g * (C.project a)⁻¹,?_⟩
  dsimp only
  rw [mul_smul,he]
  obtain ⟨k,rfl⟩ := project_surjective g
  rw [←inv_inv (project k),←map_inv,smul_project,smul_project,
    ←pfaffianActionMatrix_field,←pfaffianActionMatrix_field,Matrix.mulVec_smul]

end FiveScale

end SelmerRank.HigherRecord
