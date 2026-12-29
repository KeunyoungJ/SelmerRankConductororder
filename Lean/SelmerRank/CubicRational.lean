import SelmerRank.CubicArchFlex
import SelmerRank.CubicBodyTail
import SelmerRank.QuarticIntegralRecordCount
import SelmerRank.InvariantPairBadIdeal
import SelmerRank.IntegralBoxPacking

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix Matrix.ProjGenLinGroup NumberField Filter MulOpposite MulAction
open scoped Classical NumberField MatrixGroups Topology

namespace SelmerRank.TernaryCubic
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
open Polynomial
omit [NumberField K] [CharZero F] in
theorem hasPoint_algClosed (f : TernaryCubic F) : f.HasPoint := by
  by_cases ha : f.coordinates 0 = 0
  · refine ⟨![1,0,0],fun h => one_ne_zero (congrFun h 0),?_⟩
    change f.evalAt 1 0 0 = 0
    simp [evalAt_eq,ha]
  let a := f.coordinates
  let P := C (a 0)*X^3 + C (a 1)*X^2 + C (a 3)*X + C (a 6)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P
    (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_cubic ha]; decide)).ne'
  refine ⟨![x,1,0],fun h => one_ne_zero (congrFun h 1),?_⟩
  change f.evalAt x 1 0 = 0
  simpa [evalAt_eq,IsRoot.def,P,a] using hx

namespace ArchFlex
theorem contact_algClosed (A p q : F) (hq : q ≠ 0) : Contact A p q := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (eliminant A p q) (eliminant_leading A p q).1.ne'
  have hn : u ≠ 0 := by
    intro hz
    rw [Polynomial.IsRoot.def,hz,eliminant_zero] at hu
    exact mul_ne_zero (by norm_num : (8:F) ≠ 0) (pow_ne_zero _ hq) hu
  exact contact_of_root A p q u hn hu (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2))

theorem slope_algClosed_pointed (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (A p q : F)
    (hd : ternaryCubicDiscriminant (slopeModel A p q).coordinates ≠ 0) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧
      ∃ h i j l : F, (slopeModel A p q).transform g = pointed 0 h i j l := by
  by_cases hq : q = 0
  · subst q
    obtain ⟨g,hg,he⟩ := slope_zero_transform A p
    exact ⟨g,hg,_,_,_,_,he⟩
  obtain ⟨g,c,u,k,hg,_,he⟩ := contact_transform A p q (contact_algClosed A p q hq)
  have hc : c ≠ 0 := by
    intro h
    have hn := (transform_disc v₀ hInv (slopeModel A p q) g hg).trans_ne hd
    rw [he,coordinates_ofCoordinates,h,neg_zero] at hn
    exact hn (ternaryCubicDiscriminant_zero_first _ rfl rfl rfl)
  obtain ⟨w,hw,hw'⟩ := contact_normalize c u k hc
  exact ⟨g*w,by rw [det_mul]; exact mul_ne_zero hg hw,_,_,_,_,
    by rw [←transform_mul,he]; exact hw'⟩

end ArchFlex

theorem slope_algClosed_section (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (A B p q : F) (hD : 4*A^3+27*B^2 ≠ 0)
    (he : q^2 = p^3+A*p+B) :
    ∃ g : GL (Fin 3) F,
      (slopeModel A p q).transform g.val = ofCoordinates (ternaryCubicWeierstrass A B) := by
  obtain ⟨ha,hb⟩ := slopeModel_invariants A p q
  rw [show q^2-p^3-A*p = B by linear_combination he] at hb
  have hd : ternaryCubicDiscriminant (slopeModel A p q).coordinates ≠ 0 := by
    rw [ternaryCubic_discriminant_invariants,ha,hb,show
      -8*((-48*A)^3-(-864*B)^2) = 221184*(4*A^3+27*B^2) by ring]
    exact mul_ne_zero (by norm_num) hD
  obtain ⟨g,hg,h,i,j,l,hg'⟩ := ArchFlex.slope_algClosed_pointed v₀ hInv A p q hd
  have hh : h ≠ 0 := by
    intro hz
    have hn := (transform_disc v₀ hInv (slopeModel A p q) g hg).trans_ne hd
    rw [hg',pointed,coordinates_ofCoordinates] at hn
    exact hn (ternaryCubicDiscriminant_zero_line _ rfl rfl rfl hz)
  obtain ⟨w,hw,A',B',hw'⟩ := flex_normalize h i j l hh
  have hn : (g*w).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hg hw
  have ht : (slopeModel A p q).transform (g*w) = ofCoordinates (ternaryCubicWeierstrass A' B') := by
    rw [←transform_mul,hg',hw']
  obtain ⟨h4,h6⟩ := ternaryCubicTransform_c4c6 v₀ hInv (slopeModel A p q) (g*w) hn
  rw [ht,coordinates_ofCoordinates,ternaryCubic_c4_section,ha] at h4
  rw [ht,coordinates_ofCoordinates,ternaryCubic_c6_section,hb] at h6
  have ha' : A'=A := mul_left_cancel₀ (by norm_num : (-48:F) ≠ 0) h4
  have hb' : B'=B := mul_left_cancel₀ (by norm_num : (-864:F) ≠ 0) h6
  rw [ha',hb'] at ht
  exact ⟨GeneralLinearGroup.mkOfDetNeZero (g*w) hn,ht⟩

theorem algClosed_section (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (f : TernaryCubic F)
    (A B : F) (hD : 4*A^3+27*B^2 ≠ 0)
    (ha : ternaryCubic_c4 f.coordinates = -48*A)
    (hb : ternaryCubic_c6 f.coordinates = -864*B) :
    ∃ g : GL (Fin 3) F,
      f.transform g.val = ofCoordinates (cubicWeierstrassCoordinates A B) := by
  obtain ⟨g,hg,he⟩ := soluble_shortModel v₀ hInv f (hasPoint_algClosed f) A B hD ha hb
  let G := GeneralLinearGroup.mkOfDetNeZero g hg
  obtain ⟨s,hs⟩ := cubicSection_sign A B
  rcases he with h|⟨p,q,hpq,h⟩
  · refine ⟨G*s,?_⟩
    rw [Units.val_mul,←transform_mul,show G.val = g from rfl,h,hs]
  obtain ⟨w,hw⟩ := slope_algClosed_section v₀ hInv A B p q hD hpq
  refine ⟨G*w*s,?_⟩
  rw [Units.val_mul,Units.val_mul,←transform_mul,←transform_mul,show G.val = g from rfl,h,hw,hs]

end SelmerRank.TernaryCubic

namespace SelmerRank.CubicRational

variable {F E K : Type} [Field F] [Field E] [Field K]

def baseChange (φ : F →+* E) (f : TernaryCubic F) : TernaryCubic E :=
  TernaryCubic.ofCoordinates (fun i => φ (f.coordinates i))

theorem baseChange_injective (φ : F →+* E) : Function.Injective (baseChange φ) := by
  intro f h he
  apply (Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates)
  have ha := congrArg TernaryCubic.coordinates he
  rw [baseChange,baseChange,TernaryCubic.coordinates_ofCoordinates,
    TernaryCubic.coordinates_ofCoordinates] at ha
  exact funext fun i => φ.injective (congrFun ha i)

theorem baseChange_smul (φ : F →+* E) (g : PGL(Fin 3,F)) (f : TernaryCubic F) :
    baseChange φ (op g • f) = op (ProjGenLinGroup.map φ g) • baseChange φ f := by
  obtain ⟨G,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [ProjGenLinGroup.map_mk,cubicProjective_smul_mk,cubicProjective_smul_mk]
  exact CubicSiegel.map_transform φ G.val f

theorem baseChange_tower [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (f : TernaryCubic K) :
    baseChange (algebraMap F E) (baseChange (algebraMap K F) f) =
      baseChange (algebraMap K E) f := by
  simp only [baseChange,TernaryCubic.coordinates_ofCoordinates,←IsScalarTower.algebraMap_apply]

local notation "Ω" => AlgebraicClosure K
local notation "ι" => algebraMap K Ω
local notation "G" => PGL(Fin 3,Ω)

abbrev Stab (r : TernaryCubic K) := stabilizer Gᵐᵒᵖ (baseChange ι r)

structure Transport (r f : TernaryCubic K) where
  g : G
  spec : op g • baseChange ι f = baseChange ι r

def gal (σ : GaloisAut K) : G →* G := ProjGenLinGroup.map σ.toRingHom

theorem gal_one (g : G) : gal 1 g = g := by
  obtain ⟨H,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [gal,ProjGenLinGroup.map_mk]
  exact congrArg ProjGenLinGroup.mk (Units.ext rfl)

theorem gal_mul (σ τ : GaloisAut K) (g : G) : gal (σ*τ) g = gal σ (gal τ g) := by
  obtain ⟨H,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [gal,gal,gal,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
  rfl

theorem gal_lc (g : G) : IsLocallyConstant (fun σ => gal σ g) := by
  obtain ⟨H,rfl⟩ := ProjGenLinGroup.mk_surjective g
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ i j : Fin 3, τ (H.val i j) = σ (H.val i j) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (galoisEval_locallyConstant (H.val i j)).eventually_eq σ
  filter_upwards [h] with τ ht
  rw [gal,gal,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
  apply congrArg ProjGenLinGroup.mk
  exact Units.ext (Matrix.ext ht)

namespace Transport
variable {r f h : TernaryCubic K} (t : Transport r f)
local notation "S" => Stab r

def right (s : S) : Transport r f where
  g := t.g*s.val.unop
  spec := by rw [op_mul,op_unop,mul_smul,t.spec]; exact s.property

theorem conjugate (σ : GaloisAut K) :
    op (gal σ t.g) • baseChange ι f = baseChange ι r := by
  have hg (x : TernaryCubic K) : baseChange σ.toRingHom (baseChange ι x) = baseChange ι x := by
    simp [baseChange,TernaryCubic.coordinates_ofCoordinates,σ.commutes]
  have he := congrArg (baseChange σ.toRingHom) t.spec
  rw [baseChange_smul,hg,hg] at he
  exact he

def act (σ : GaloisAut K) (s : S) : S :=
  ⟨op (t.g⁻¹ * gal σ (t.right s).g),by
    rw [mem_stabilizer_iff,op_mul,mul_smul,op_inv,←t.spec,inv_smul_smul,
      (t.right s).conjugate,t.spec]⟩

theorem act_one (s : S) : t.act 1 s = s := by
  apply Subtype.ext
  change op (t.g⁻¹ * gal 1 (t.g*s.val.unop)) = s.val
  rw [gal_one,inv_mul_cancel_left,op_unop]

theorem act_mul (σ τ : GaloisAut K) (s : S) : t.act (σ*τ) s = t.act σ (t.act τ s) := by
  apply Subtype.ext
  change op (t.g⁻¹*gal (σ*τ) (t.g*s.val.unop)) =
    op (t.g⁻¹*gal σ (t.g*(t.g⁻¹*gal τ (t.g*s.val.unop))))
  rw [gal_mul,mul_inv_cancel_left]

def perm : GaloisAut K →* Equiv.Perm S where
  toFun σ := {
    toFun := t.act σ
    invFun := t.act σ⁻¹
    left_inv s := by rw [←t.act_mul,inv_mul_cancel,t.act_one]
    right_inv s := by rw [←t.act_mul,mul_inv_cancel,t.act_one] }
  map_one' := Equiv.ext t.act_one
  map_mul' σ τ := Equiv.ext (t.act_mul σ τ)

def action [Finite S] : FiniteGaloisAction K (Equiv.Perm S) := by
  refine ⟨t.perm,(IsLocallyConstant.iff_eventually_eq _).mpr ?_⟩
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ s : S, gal τ (t.right s).g = gal σ (t.right s).g :=
    Filter.eventually_all.mpr fun s => (gal_lc (t.right s).g).eventually_eq σ
  filter_upwards [h] with τ ht
  exact Equiv.ext fun s => Subtype.ext (congrArg (fun x => op (t.g⁻¹*x)) (ht s))

theorem mem_ker [Finite S] (σ : GaloisAut K) :
    σ ∈ t.action.val.ker ↔ ∀ s : S, gal σ (t.right s).g = (t.right s).g := by
  change t.perm σ=1 ↔ _
  constructor
  · intro he s
    have hh := congrArg (fun u : Equiv.Perm S => (u s).val.unop) he
    change t.g⁻¹*gal σ (t.right s).g = s.val.unop at hh
    exact inv_mul_eq_iff_eq_mul.mp hh
  · intro he
    apply Equiv.ext
    intro s
    apply Subtype.ext
    change op (t.g⁻¹*gal σ (t.right s).g) = s.val
    rw [he,right,inv_mul_cancel_left,op_unop]

theorem rational_orbit [CharZero K] [Finite S] (t' : Transport r h)
    (he : t.action = t'.action) :
    orbitRel (PGL(Fin 3,K))ᵐᵒᵖ (TernaryCubic K) f h := by
  have hfix : projectiveLinearFixed (t'.g*t.g⁻¹) := by
    intro σ
    have hh := congrArg (fun ρ : FiniteGaloisAction K (Equiv.Perm S) =>
      (ρ.val σ 1).val.unop) he
    change t.g⁻¹ * gal σ (t.g*1) = t'.g⁻¹ * gal σ (t'.g*1) at hh
    rw [mul_one,mul_one] at hh
    change gal σ (t'.g*t.g⁻¹) = t'.g*t.g⁻¹
    rw [map_mul,map_inv,←mul_inv_cancel_left t'.g (gal σ t'.g),←hh]
    group
  obtain ⟨a,ha⟩ := (projectiveLinear_fixed_iff_range _).mp hfix
  refine ⟨op a, baseChange_injective ι ?_⟩
  rw [baseChange_smul,ha,op_mul,mul_smul,op_inv,t'.spec,←t.spec,inv_smul_smul]

end Transport

abbrev Index := Fin 3 × Fin 3

/-- Conjugation on the matrix algebra, written in the matrix-unit basis. -/
def ad : PGL(Fin 3,F) →* Matrix Index Index F where
  toFun g := Matrix.of fun i j => cubicAdjoint g (Matrix.single j.1 j.2 1) i.1 i.2
  map_one' := by
    ext ⟨i,j⟩ ⟨r,s⟩
    simp [cubicAdjoint_one,Matrix.single_apply,Matrix.one_apply,eq_comm]
  map_mul' := by
    intro g h
    obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
    obtain ⟨B,rfl⟩ := ProjGenLinGroup.mk_surjective h
    ext ⟨i,j⟩ ⟨r,s⟩
    rw [←map_mul,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.of_apply,cubicAdjoint_single,Units.val_mul,_root_.mul_inv_rev,Matrix.mul_apply,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem ad_map (φ : F →+* E) (g : PGL(Fin 3,F)) :
    φ.mapMatrix (ad g) = ad (ProjGenLinGroup.map φ g) := by
  ext ⟨r,s⟩ ⟨i,j⟩
  have h := cubicAdjoint_map φ g (Matrix.single i j 1)
  rw [Matrix.map_single,map_one] at h
  exact congrFun (congrFun h r) s

theorem ad_eq_one (g : PGL(Fin 3,F)) (he : ad g = 1) : g = 1 := by
  apply cubicAdjoint_eq_one_of_units
  intro i j
  ext r s
  rw [←map_one ad] at he
  have h := congrFun (congrFun he (r,s)) (i,j)
  change cubicAdjoint g _ r s = cubicAdjoint 1 (Matrix.single i j 1) r s at h
  rwa [cubicAdjoint_one] at h

/-- In residue characteristic prime to n, the n-torsion in a principal
congruence kernel is trivial. The geometric sum reduces to n times I. -/
theorem torsion_reduction {R : Type} [CommRing R] [IsLocalRing R]
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I R)
    (n : ℕ) (hn : (n : IsLocalRing.ResidueField R) ≠ 0)
    (hp : A^n = 1) (ha : (IsLocalRing.residue R).mapMatrix A = 1) : A = 1 := by
  let T := ∑ i ∈ Finset.range n, A^i
  have he : (IsLocalRing.residue R).mapMatrix T =
      (n : IsLocalRing.ResidueField R) • (1 : Matrix I I (IsLocalRing.ResidueField R)) := by
    simp only [T,map_sum,map_pow,ha,one_pow,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
  have hd : IsUnit T.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det,he,Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ hn
  have hm : T*(A-1)=0 := by unfold T; rw [geom_sum_mul,hp,sub_self]
  have h := congrArg (T⁻¹ * ·) hm
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd,mul_zero] at h
  exact sub_eq_zero.mp h

theorem projective_fixed_descends (H : Subgroup (GaloisAut K)) (q : G)
    (hq : ∀ σ ∈ H, gal σ q=q) :
    ∃ Q : PGL(Fin 3,IntermediateField.fixedField H),
      ProjGenLinGroup.map (algebraMap (IntermediateField.fixedField H) Ω) Q=q := by
  obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective q
  obtain ⟨i,j,hij⟩ := generalLinear_exists_nonzero_entry A
  let u := Units.mk0 (A i j) hij
  let g := A*GeneralLinearGroup.scalar (Fin 3) u⁻¹
  have he : g i j=1 := by
    unfold g
    rw [generalLinear_right_scalar_entry]
    exact inv_mul_cancel₀ hij
  have hg : ProjGenLinGroup.mk g=q := by
    unfold g
    rw [map_mul,mk_scalar,mul_one,hA]
  let L := IntermediateField.fixedField H
  have hmem (r s : Fin 3) : g r s ∈ L := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    have h : ProjGenLinGroup.mk (GeneralLinearGroup.map σ.toRingHom g)=ProjGenLinGroup.mk g := by
      rw [←ProjGenLinGroup.map_mk,hg]; exact hq σ hσ
    obtain ⟨t,ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
    have hentry := congrArg (fun x : GL (Fin 3) Ω => x i j) ht
    rw [generalLinear_right_scalar_entry,GeneralLinearGroup.map_apply,he,map_one,mul_one] at hentry
    have ht₁ : t=1 := Units.ext hentry
    rw [ht₁,map_one,mul_one] at ht
    exact congrArg (fun x : GL (Fin 3) Ω => x r s) ht
  let B : Matrix (Fin 3) (Fin 3) L := fun r s => ⟨g r s,hmem r s⟩
  have hd : B.det ≠ 0 := by
    intro hz
    have h := congrArg (algebraMap L Ω) hz
    rw [RingHom.map_det,map_zero] at h
    exact g.det_ne_zero h
  let Q := GeneralLinearGroup.mkOfDetNeZero B hd
  refine ⟨ProjGenLinGroup.mk Q,?_⟩
  rw [ProjGenLinGroup.map_mk,←hg]
  exact congrArg ProjGenLinGroup.mk (Units.ext rfl)

open IsDedekindDomain HeightOneSpectrum
variable {L : Type} [Field L] [NumberField K] [NumberField L] [Algebra K L]

theorem good_local (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : localValuation v (f.discriminant v) = 1)
    (g : LocalCubicPGL v) (hg : (g • f).IsLocalIntegral v) : g ∈ localCubicU v := by
  have hn : f.discriminant v ≠ 0 := fun hz => by rw [hz,map_zero] at hd; exact zero_ne_one hd
  have hraw : ternaryCubicDiscriminant (f.localIntegralCoeffs v hf) ≠ 0 := by
    intro h
    exact hn (by rw [← f.localIntegralDiscriminant_map v hf,h,ZeroMemClass.coe_zero])
  have hν : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))=0 := by
    apply residueThreshold_injective
    rw [←localNatOrder_val v _ hraw,f.localIntegralDiscriminant_map v hf,hd]
    simp [residueThreshold]
  have hc : Nat.card (LocalCubicAdmissible v f)=1 := by
    rw [localCubicAdmissible_card]
    exact admissibleCubicCosets_good_card v hInv _ hf hn hν
  let h := (Nat.card_eq_one_iff_unique.mp hc).1
  have he := h.elim
    (admissibleCosetMk (localCubicU v) f id (fun x => x.IsLocalIntegral v) 1 (by simpa using hf))
    (admissibleCosetMk (localCubicU v) f id (fun x => x.IsLocalIntegral v) g hg)
  let P := fun x : TernaryCubic (LocalField v) => x.IsLocalIntegral v
  have hh : QuotientGroup.rightRel (localCubicU v) 1 g :=
    @Quotient.exact _ (admissibleCosetSetoid (localCubicU v) f id P)
      ⟨1,by simpa [P] using hf⟩ ⟨g,hg⟩ he
  simpa only [QuotientGroup.rightRel_apply,inv_one,mul_one] using hh

theorem integral_adjoint (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (w : FinitePrime L) [w.asIdeal.LiesOver v.asIdeal] (f r : TernaryCubic K)
    (hf : ∀ i, v.valuation K (f.coordinates i) ≤ 1)
    (hr : ∀ i, v.valuation K (r.coordinates i) ≤ 1)
    (hd : v.valuation K (ternaryCubicDiscriminant f.coordinates) = 1)
    (g : PGL(Fin 3,L)) (hg : op g • baseChange (algebraMap K L) f = baseChange (algebraMap K L) r) :
    ∀ i j, w.valuation L (ad g i j) ≤ 1 := by
  let φ := algebraMap K L
  let ψ := algebraMap L (LocalField w)
  let x := baseChange ψ (baseChange φ f)
  have hι : FisherCubicDiscriminantInvariant w := fun y A hA => TernaryCubic.transform_disc v hInv y A hA
  have hi (y : TernaryCubic K) (hy : ∀ i, v.valuation K (y.coordinates i) ≤ 1) :
      (baseChange ψ (baseChange φ y)).IsLocalIntegral w := by
    intro i
    simp only [baseChange,TernaryCubic.coordinates_ofCoordinates,ψ,φ,
      localValuation_algebraMap,←valuation_liesOver L v w]
    exact pow_le_one₀ zero_le (hy i)
  have hx : localValuation w (x.discriminant w)=1 := by
    unfold x TernaryCubic.discriminant baseChange
    rw [TernaryCubic.coordinates_ofCoordinates,TernaryCubic.coordinates_ofCoordinates,
      ←ternaryCubicDiscriminant_map,←ternaryCubicDiscriminant_map]
    rw [show ψ=algebraMap L (LocalField w) from rfl,localValuation_algebraMap,
      ←valuation_liesOver L v w,hd,one_pow]
  have hq : (op (ProjGenLinGroup.map ψ g) • x).IsLocalIntegral w := by
    unfold x
    rw [←baseChange_smul,hg]
    exact hi r hr
  have hu := good_local w hι x (hi f hf) hx _ hq
  intro i j
  rw [←localValuation_algebraMap]
  change localValuation w ((ψ.mapMatrix (ad g)) i j) ≤ 1
  rw [ad_map]
  exact (localCubicU_iff_adjoint w _).mp hu j.1 j.2 i.1 i.2

omit [NumberField K] in
theorem inertia_fixes (w : FinitePrime L) (σ : w.asIdeal.inertia (L≃ₐ[K]L))
    (g : PGL(Fin 3,L))
    (hg : ∀ i j, w.valuation L (ad g i j) ≤ 1)
    (hi : ∀ i j, w.valuation L (ad g⁻¹ i j) ≤ 1)
    (n : ℕ) (hn : (n : IsLocalRing.ResidueField (w.valuation L).valuationSubring) ≠ 0)
    (hp : (g⁻¹ * ProjGenLinGroup.map σ.val.toRingHom g)^n = 1) :
    ProjGenLinGroup.map σ.val.toRingHom g = g := by
  let R := (w.valuation L).valuationSubring
  let φ := R.subtype
  let ψ := IsLocalRing.residue R
  let A : Matrix Index Index R := fun i j => ⟨ad g i j,hg i j⟩
  let B : Matrix Index Index R := fun i j => ⟨ad g⁻¹ i j,hi i j⟩
  let C : Matrix Index Index R := fun i j => ⟨σ.val (ad g i j),globalInertia_fraction w σ _ (hg i j)⟩
  have hφ : Function.Injective (φ.mapMatrix (m:=Index)) := by
    intro X Y h
    exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have he : B*A=1 := by
    apply hφ
    rw [map_one,map_mul]
    change ad g⁻¹ * ad g = 1
    rw [←map_mul,inv_mul_cancel,map_one]
  have hc : ψ.mapMatrix C=ψ.mapMatrix A :=
    Matrix.ext fun i j => globalInertia_fraction_residue w σ _ (hg i j)
  have ht : ψ.mapMatrix (B*C)=1 := by rw [map_mul,hc,←map_mul,he,map_one]
  have hl : φ.mapMatrix (B*C) = ad (g⁻¹ * ProjGenLinGroup.map σ.val.toRingHom g) := by
    rw [map_mul,map_mul,←ad_map]
    rfl
  have hh : (B*C)^n=1 := by
    apply hφ
    rw [map_pow,hl,←map_pow,hp,map_one,map_one]
  have hh' := torsion_reduction (B*C) n hn hh ht
  rw [hh',map_one] at hl
  exact (inv_mul_eq_one.mp (ad_eq_one _ hl.symm)).symm

theorem pgl_map_one (φ : F →+* E) (g : PGL(Fin 3,F))
    (hg : ProjGenLinGroup.map φ g = 1) : g = 1 := by
  have h := ad_map φ g
  rw [hg,map_one,←map_one φ.mapMatrix] at h
  apply ad_eq_one
  exact Matrix.ext fun i j => φ.injective (congrFun (congrFun h i) j)

def Good (v : FinitePrime K) (f : TernaryCubic K) : Prop :=
  (∀ i, v.valuation K (f.coordinates i) ≤ 1) ∧
  v.valuation K (ternaryCubicDiscriminant f.coordinates) = 1

namespace Transport
variable {r f : TernaryCubic K} (t : Transport r f)
local notation "S" => Stab r

omit [NumberField K] in
theorem relative_pow (τ : GaloisAut K) :
    (t.g⁻¹ * gal τ t.g) ^ Nat.card S = 1 := by
  let d : S := ⟨op (t.g⁻¹ * gal τ t.g),by
    rw [mem_stabilizer_iff,op_mul,mul_smul,op_inv,←t.spec,inv_smul_smul,
      t.conjugate,t.spec]⟩
  have hh := congrArg Subtype.val (pow_card_eq_one' (x:=d))
  change (op (t.g⁻¹ * gal τ t.g)) ^ Nat.card S = 1 at hh
  rwa [← op_pow,← op_one,op_injective.eq_iff] at hh

theorem fixes_of_defined (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (hf : Good v f) (hr : Good v r) (hn : (Nat.card S : 𝓞 K) ∉ v.asIdeal)
    (D : IntermediateField K Ω) [FiniteDimensional K D] [NumberField D] [IsGalois K D]
    (w : FinitePrime D) [w.asIdeal.LiesOver v.asIdeal] (σ : w.asIdeal.inertia (D≃ₐ[K]D))
    (τ : GaloisAut K) (hτ : τ.restrictNormal D=σ.val)
    (g : PGL(Fin 3,D)) (hg : ProjGenLinGroup.map (algebraMap D Ω) g = t.g) :
    gal τ t.g=t.g := by
  let φ := algebraMap D Ω
  let σg := ProjGenLinGroup.map σ.val.toRingHom g
  have hc : ProjGenLinGroup.map φ σg = gal τ t.g := by
    rw [←hg]
    unfold σg gal
    obtain ⟨G₀,rfl⟩ := ProjGenLinGroup.mk_surjective g
    simp only [ProjGenLinGroup.map_mk]
    apply congrArg ProjGenLinGroup.mk
    apply Units.ext
    ext i j
    change algebraMap D Ω (σ.val (G₀ i j)) = τ (algebraMap D Ω (G₀ i j))
    rw [←AlgEquiv.restrictNormal_commutes τ D (G₀ i j),hτ]
  have hp : (g⁻¹*σg)^Nat.card S=1 := by
    apply pgl_map_one φ
    rw [map_pow,map_mul,map_inv,hc,hg]
    exact t.relative_pow τ
  have he : op g • baseChange (algebraMap K D) f = baseChange (algebraMap K D) r := by
    apply baseChange_injective (algebraMap D Ω)
    rw [baseChange_smul,baseChange_tower,baseChange_tower,hg,t.spec]
  have he' : op g⁻¹ • baseChange (algebraMap K D) r = baseChange (algebraMap K D) f := by
    rw [op_inv,←he,inv_smul_smul]
  have hz : (Nat.card S : IsLocalRing.ResidueField (w.valuation D).valuationSubring) ≠ 0 := by
    intro h
    apply hn
    rw [Ideal.mem_of_liesOver w.asIdeal v.asIdeal,map_natCast,←primeValuationRingMap_residue_eq_zero,
      map_natCast,map_natCast]
    exact h
  have heq : σg=g := inertia_fixes w σ g (integral_adjoint v hInv w f r hf.1 hr.1 hf.2 g he)
    (integral_adjoint v hInv w r f hr.1 hf.1 hr.2 g⁻¹ he') _ hz hp
  rw [←hc,heq,hg]

theorem unramified [Finite (Stab r)] (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (hf : Good v f) (hr : Good v r) (hn : (Nat.card S : 𝓞 K) ∉ v.asIdeal) :
    letI : FiniteDimensional K t.action.field := t.action.finite_galois.1
    letI : NumberField t.action.field := NumberField.of_module_finite K _
    Algebra.IsUnramifiedIn (𝓞 t.action.field) v.asIdeal := by
  let ρ := t.action
  let L := ρ.field
  obtain ⟨hfin,hgal⟩ := ρ.finite_galois
  let : FiniteDimensional K L := hfin
  let : IsGalois K L := hgal
  let : NumberField L := NumberField.of_module_finite K L
  intro P hP hPv
  have hne : P≠⊥ := by
    intro he
    have hh : v.asIdeal=P.under (𝓞 K) := Ideal.over_def P v.asIdeal
    apply v.ne_bot
    rw [hh,he,Ideal.under,Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L)) (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
  let w : FinitePrime L := ⟨P,hP,hne⟩
  let : w.asIdeal.LiesOver v.asIdeal := hPv
  have htriv (σ : P.inertia (L≃ₐ[K]L)) : σ=1 := by
    let τ : GaloisAut K := σ.val.liftNormal Ω
    have hτ : τ.restrictNormal L=σ.val := AlgEquiv.restrict_liftNormal Ω σ.val
    have hfix : τ∈ρ.val.ker := by
      apply (t.mem_ker τ).mpr
      intro s
      obtain ⟨g,hg⟩ := projective_fixed_descends ρ.val.ker (t.right s).g
        (fun δ hδ => (t.mem_ker δ).mp hδ s)
      exact (t.right s).fixes_of_defined v hInv hf hr hn L w σ τ hτ g hg
    have hfixL : τ∈L.fixingSubgroup := by
      rw [FiniteGaloisAction.fixingSubgroup]
      exact hfix
    apply Subtype.ext
    rw [← hτ]
    ext a : 1
    apply Subtype.ext
    change algebraMap L Ω (τ.restrictNormal L a)=a.val
    rw [AlgEquiv.restrictNormal_commutes]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfixL a.val a.property
  let : Subsingleton (P.inertia (L≃ₐ[K]L)) := ⟨fun a b=>(htriv a).trans (htriv b).symm⟩
  have hcard : Nat.card (P.inertia (L≃ₐ[K]L))=1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨1⟩⟩
  have he := Ideal.card_inertia_eq_ramificationIdxIn («G»:=(L≃ₐ[K]L)) v.asIdeal P
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P (L≃ₐ[K]L)]
  exact he.symm.trans hcard


theorem supported [Finite (Stab r)] (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (T : Finset (FinitePrime K)) (hs : ∀ v ∉ T, Good v f ∧ Good v r) :
    supportedDiscriminant ((NumberField.discr K).natAbs*Nat.card S*(∏ v∈T,v.asIdeal.absNorm))
      t.action.absoluteField := by
  intro p hp hd
  let ρ := t.action
  let L := ρ.field
  obtain ⟨hfd,hgal⟩ := ρ.finite_galois
  let : NumberField L := NumberField.of_module_finite K L
  let : IsGalois K L := hgal
  have heq : NumberField.discr L=NumberField.discr ρ.absoluteField.val :=
    NumberField.discr_eq_discr_of_algEquiv L ((L.restrictScalars ℚ).equivMap (absoluteEmbedding K))
  change (p:ℤ)∣NumberField.discr ρ.absoluteField.val at hd
  rw [← heq] at hd
  by_contra h
  rw [hp.dvd_mul,hp.dvd_mul,not_or,not_or] at h
  have hK : ¬ (p:ℤ)∣NumberField.discr K := by simpa [← Int.natAbs_dvd_natAbs] using h.1.1
  apply (not_dvd_discr_of_unramified (L:=L) hp hK _) hd
  intro v hv
  have hnot : v∉T := fun hv' => h.2 (prime_dvd_primeSetNorm_nat hp T v hv' hv)
  have hn : (Nat.card S : 𝓞 K) ∉ v.asIdeal := by
    have hp' : residueCharacteristic v = p :=
      (Nat.prime_dvd_prime_iff_eq (residueCharacteristic_prime v) hp).mp
        (ringChar.dvd ((residue_nat_eq_zero_iff v p).mpr hv))
    intro hn'
    apply h.1.2
    rw [←hp']
    exact ringChar.dvd ((residue_nat_eq_zero_iff v _).mpr hn')
  exact t.unramified v (hInv v) (hs v hnot).1 (hs v hnot).2 hn

end Transport

/-- The short equation has discriminant -157464 times the raw ternary cubic
discriminant. A unit discriminant therefore gives a good integral model. -/
theorem model_good (x : Fin 10 → 𝓞 K) (hx : ternaryCubicDeltaStarData.eval x ≠ 0)
    (v : FinitePrime K)
    (hv : v ∉ coeffSupport (shortCurve (ternaryCubicExplicitInvariantPair.pairOfVector x hx)).Δ) :
    Good v (CubicPoint.cubicIntegralModel x) := by
  rw [ternaryCubicExplicitInvariantPair.pairOfVector_discriminant,mem_coeffSupport,not_ne_iff] at hv
  have hd := hx
  rw [ternaryCubicDeltaStar_eval] at hd hv
  have hf := (mul_ne_zero_iff.mp hd).2
  rw [map_mul,coeffOrder_mul v ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective _ _)).mpr (mul_ne_zero_iff.mp hd).1)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hf)] at hv
  have ha := globalInteger_coeffOrder_nonneg v (-157464 : 𝓞 K)
  have hb := globalInteger_coeffOrder_nonneg v (ternaryCubicDiscriminant x)
  have ho : coeffOrder v (algebraMap (𝓞 K) K (ternaryCubicDiscriminant x))=0 := by omega
  constructor
  · intro i
    rw [CubicPoint.cubicIntegralModel,TernaryCubic.coordinates_ofCoordinates]
    exact v.valuation_le_one _
  · rw [CubicPoint.cubicIntegralModel,TernaryCubic.coordinates_ofCoordinates,
      ←ternaryCubicDiscriminant_map x (algebraMap (𝓞 K) K),
      valuation_eq_exp_coeffOrder v ((map_ne_zero_iff _
        (FaithfulSMul.algebraMap_injective _ _)).mpr hf),ho,neg_zero,WithZero.exp_zero]

theorem support_norm (x : Fin 10 → 𝓞 K) (hx : ternaryCubicDeltaStarData.eval x ≠ 0)
    (p : Pair K) (hp : ternaryCubicExplicitInvariantPair.pairOfVector x hx = p) :
    primeSetNorm (coeffSupport (shortCurve p).Δ) ≤
      orderProduct (fun v => coeffOrder v (shortCurve p).Δ) := by
  let d := (shortCurve p).Δ
  rw [orderProduct_eq_prod _ (coeffSupport d) (fun v hv =>
    not_not.mp (fun h => hv ((mem_coeffSupport d v).mpr h)))]
  unfold primeSetNorm
  apply Finset.prod_le_prod₀ (fun v _ => (primeNorm_pos v).le)
  intro v hv
  have hne := (mem_coeffSupport d v).mp hv
  have hν : 0 ≤ coeffOrder v d := by
    unfold d
    rw [←hp,ternaryCubicExplicitInvariantPair.pairOfVector_discriminant]
    exact globalInteger_coeffOrder_nonneg v _
  simpa only [zpow_one] using
    (zpow_le_zpow_right₀ (primeNorm_one_le v) (show (1:ℤ) ≤ coeffOrder v d by omega))

def sectionModel (p : Pair K) : TernaryCubic Ω :=
  TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (ι (p.val.1 / 6^4)) (ι (p.val.2 / 6^6)))

theorem normalize (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (x : Fin 10 → 𝓞 K) (hx : ternaryCubicDeltaStarData.eval x ≠ 0)
    (p : Pair K) (hp : ternaryCubicExplicitInvariantPair.pairOfVector x hx = p) :
    ∃ g : Gᵐᵒᵖ, g • baseChange ι (CubicPoint.cubicIntegralModel x) = sectionModel p := by
  let f := CubicPoint.cubicIntegralModel x
  have ha : p.val.1 = -27*ternaryCubic_c4 f.coordinates := by
    rw [←hp,show (ternaryCubicExplicitInvariantPair.pairOfVector x hx).val.1 =
        ternaryCubicExplicitInvariantPair.evalA f.coordinates by
          rw [show f=CubicPoint.cubicIntegralModel x from rfl,CubicPoint.cubicIntegralModel,TernaryCubic.coordinates_ofCoordinates]; rfl,
      (ternaryCubicExplicitInvariant_eval _).1]
  have hb : p.val.2 = -54*ternaryCubic_c6 f.coordinates := by
    rw [←hp,show (ternaryCubicExplicitInvariantPair.pairOfVector x hx).val.2 =
        ternaryCubicExplicitInvariantPair.evalB f.coordinates by
          rw [show f=CubicPoint.cubicIntegralModel x from rfl,CubicPoint.cubicIntegralModel,TernaryCubic.coordinates_ofCoordinates]; rfl,
      (ternaryCubicExplicitInvariant_eval _).2]
  let A := p.val.1 / 6^4
  let B := p.val.2 / 6^6
  have hd : 4*A^3+27*B^2 ≠ 0 := by
    intro h
    apply p.property
    unfold A B at h
    linear_combination 2176782336 * h
  have he : 4*(ι A)^3+27*(ι B)^2 ≠ 0 := by
    simpa only [map_add,map_mul,map_ofNat,map_pow] using (map_ne_zero ι).mpr hd
  have ha' : ternaryCubic_c4 (baseChange ι f).coordinates = -48 * ι A := by
    rw [baseChange,TernaryCubic.coordinates_ofCoordinates,←ternaryCubic_c4_map,
      show A=p.val.1 / 6^4 from rfl,ha]
    simp only [map_div₀,map_pow,map_mul,map_neg,map_ofNat]
    ring
  have hb' : ternaryCubic_c6 (baseChange ι f).coordinates = -864 * ι B := by
    rw [baseChange,TernaryCubic.coordinates_ofCoordinates,←ternaryCubic_c6_map,
      show B=p.val.2 / 6^6 from rfl,hb]
    simp only [map_div₀,map_pow,map_mul,map_neg,map_ofNat]
    ring
  obtain ⟨g,hg⟩ := TernaryCubic.algClosed_section v₀ hInv (baseChange ι f) _ _ he ha' hb'
  exact ⟨op (ProjGenLinGroup.mk g),by rw [cubicProjective_smul_mk]; exact hg⟩

/-- H, Lemma rational-orbits, at level 3. This bound is uniform in
the invariant pair and all restrictions imposed on the integral vectors.
The initial transporter target is an integral member of the family. -/
theorem count (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ Z ≥ (0:ℝ), ∀ p : Pair K,
      orderProduct (fun v => coeffOrder v (shortCurve p).Δ) ≤ Z →
      ∀ {X : Type} (x : X → Fin 10 → 𝓞 K)
        (hx : ∀ u, ternaryCubicDeltaStarData.eval (x u) ≠ 0),
        (∀ u, ternaryCubicExplicitInvariantPair.pairOfVector (x u) (hx u) = p) →
        (∀ u w, orbitRel (PGL(Fin 3,K))ᵐᵒᵖ (TernaryCubic K) (CubicPoint.cubicIntegralModel (x u)) (CubicPoint.cubicIntegralModel (x w)) → u=w) →
      Finite X ∧ (Nat.card X:ℝ) ≤ c*Z^ε := by
  obtain ⟨M,hM⟩ := CubicPoint.cubicSection_stabilizer_bound
  let B := M.factorial
  let D := (NumberField.discr K).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  obtain ⟨c,hc,hcount⟩ := bounded_field_count_epsilon C hf (Module.finrank ℚ K*B) ε he
  refine ⟨c*(B^B:ℕ)*((D:ℝ)*M)^ε,by positivity,?_⟩
  intro Z hZ p hΔ X x hx hp hi
  by_cases hX : Nonempty X
  case neg =>
    let : IsEmpty X := not_nonempty_iff.mp hX
    refine ⟨inferInstance,?_⟩
    rw [show Nat.card X = 0 by simp, Nat.cast_zero]
    positivity
  let a := hX.some
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  choose g hg using fun u => normalize v₀ (hInv v₀) (x u) (hx u) p (hp u)
  let r := CubicPoint.cubicIntegralModel (x a)
  let H := Stab r
  let T := coeffSupport (shortCurve p).Δ
  have hT : primeSetNorm T ≤ Z := (support_norm _ (hx a) p (hp a)).trans hΔ
  have hgood (u : X) (v : FinitePrime K) (hv : v ∉ T) : Good v (CubicPoint.cubicIntegralModel (x u)) :=
    model_good _ (hx u) v (by rw [hp]; exact hv)
  let e := (stabilizerEquivStabilizerOfOrbitRel
    (show orbitRel Gᵐᵒᵖ (TernaryCubic Ω) (baseChange ι r) (sectionModel p) from
      ⟨(g a)⁻¹,by rw [←hg a]; exact inv_smul_smul _ _⟩)).toEquiv
  let : Finite (stabilizer Gᵐᵒᵖ (sectionModel p)) :=
    cubicSection_stabilizer_finite _ _
  let : Finite H := Finite.of_equiv _ e.symm
  have hcard : Nat.card H ≤ M := (Nat.card_congr e).le.trans (hM _ _)
  have hB : Nat.card (Equiv.Perm H) ≤ B := by
    rw [Nat.card_perm]
    exact Nat.factorial_le hcard
  let t (u : X) : Transport r (CubicPoint.cubicIntegralModel (x u)) :=
    ⟨((g a)⁻¹*g u).unop,by rw [op_unop,mul_smul,hg,←hg a,inv_smul_smul]⟩
  let ρ : X → FiniteGaloisAction K (Equiv.Perm H) := fun u => (t u).action
  have hinj : Function.Injective ρ := fun u w hw =>
    hi u w ((t u).rational_orbit (t w) hw)
  let N := D*Nat.card H*(∏ v∈T,v.asIdeal.absNorm)
  have hN : 0 < N := Nat.mul_pos (Nat.mul_pos hD Nat.card_pos) (primeSetNorm_nat_pos T)
  have hs (u : X) : supportedDiscriminant N (ρ u).absoluteField :=
    (t u).supported hInv T (fun v hv => ⟨hgood u v hv,hgood a v hv⟩)
  obtain ⟨encode,hencode⟩ := finiteGaloisAction_code ρ hinj N B hB hs
  obtain ⟨hfields,hbound⟩ := hcount N hN
  obtain ⟨hfin,hbound'⟩ := finite_encoded_classes hfields encode hencode
  refine ⟨hfin,?_⟩
  have hnum : (Nat.card X:ℝ) ≤ ((boundedSupport (Module.finrank ℚ K*B) N).ncard:ℝ)*(B^B:ℕ) :=
    by exact_mod_cast hbound'
  have hNZ : (N:ℝ) ≤ (D:ℝ)*M*Z := by
    unfold N
    rw [Nat.cast_mul,Nat.cast_mul,primeSetNorm_nat_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity))
      hT (primeSetNorm_pos T).le (by positivity)
  refine hnum.trans ((mul_le_mul_of_nonneg_right hbound (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hNZ he.le) hc) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hZ]
  ring


abbrev RationalOrbits {Y : Type} (x : Y → Fin 10 → 𝓞 K) :=
  Quotient (Setoid.comap (fun y => CubicPoint.cubicIntegralModel (x y))
    (orbitRel (PGL(Fin 3,K))ᵐᵒᵖ (TernaryCubic K)))

theorem quotient_count (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ Z ≥ (0:ℝ), ∀ p : Pair K,
      orderProduct (fun v => coeffOrder v (shortCurve p).Δ) ≤ Z →
      ∀ {Y : Type} (x : Y → Fin 10 → 𝓞 K)
        (hx : ∀ y, ternaryCubicDeltaStarData.eval (x y) ≠ 0),
        (∀ y, ternaryCubicExplicitInvariantPair.pairOfVector (x y) (hx y) = p) →
      Finite (RationalOrbits x) ∧ (Nat.card (RationalOrbits x):ℝ) ≤ c*Z^ε := by
  obtain ⟨c,hc,h⟩ := count hInv C hf ε he
  refine ⟨c,hc,?_⟩
  intro Z hZ p hd Y x hx hp
  apply h Z hZ p hd (fun o : RationalOrbits x => x o.out) (fun o => hx o.out) (fun o => hp o.out)
  intro o o' ho
  rw [←Quotient.out_eq o,←Quotient.out_eq o']
  exact Quotient.sound ho

/-- Uniform over the finite set of cleared pairs in the tail, including
an empty set. Only the constant B and exponent affect the loss. -/
theorem sup_bound (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (ε : ℝ) (he : 0 < ε)
    (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ Z > (0:ℝ), ∀ p : Finset (Pair K),
      (∀ y ∈ p, orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z) →
      ∀ {Y : Pair K → Type} (x : ∀ y, Y y → Fin 10 → 𝓞 K)
        (hx : ∀ y u, ternaryCubicDeltaStarData.eval (x y u) ≠ 0),
        (∀ y u, ternaryCubicExplicitInvariantPair.pairOfVector (x y u) (hx y u) = y) →
      let U := p.sup fun y => Nat.card (RationalOrbits (x y))
      (U:ℝ) * Z^(-ε) ≤ c := by
  obtain ⟨c,hc,h⟩ := quotient_count hInv C hf ε he
  refine ⟨c*B^ε,by positivity,?_⟩
  intro Z hZ p hd Y x hx hp
  dsimp only
  rcases p.eq_empty_or_nonempty with rfl|hne
  · simpa using (show 0 ≤ c*B^ε by positivity)
  obtain ⟨y,hy,hs⟩ := p.exists_mem_eq_sup hne (fun y => Nat.card (RationalOrbits (x y)))
  rw [hs]
  refine (mul_le_mul_of_nonneg_right (h _ (mul_pos hB hZ).le _ (hd y hy) (x y) (hx y) (hp y)).2
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hB.le hZ.le,←mul_assoc,mul_assoc,←Real.rpow_add hZ,add_neg_cancel,
    Real.rpow_zero,mul_one]

end SelmerRank.CubicRational

namespace SelmerRank.CubicPoint
variable {K : Type} [Field K] [NumberField K]

theorem cubicRationalFiber_sup (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (ε : ℝ) (he : 0 < ε)
    (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ Z > (0:ℝ), ∀ p : Finset (Pair K),
      (∀ y ∈ p, orderProduct (fun v => coeffOrder v (shortCurve y).Δ) ≤ B*Z) →
      ∀ (E : Finset (FinitePrime K)) (L R : ℝ),
      let U := p.sup fun y => Nat.card (CubicRationalFiberOrbits E y L R)
      (U:ℝ) * Z^(-ε) ≤ c := by
  obtain ⟨c,hc,h⟩ := CubicRational.sup_bound hInv C hf ε he B hB
  refine ⟨c,hc,?_⟩
  intro Z hZ p hd E L R
  exact h Z hZ p hd (fun y (u : CubicIntegralFiber E y L R) => u.val.val)
    (fun _ u => u.val.property) (fun _ u => u.property.1)

end SelmerRank.CubicPoint
