import SelmerRank.QuarticTorsionBridge
import SelmerRank.SelmerGroup
import SelmerRank.ProjectiveLinearDescent

/-! The geometric transporter gives an actual continuous class.
We work with right changes of variables, before passing to opposite groups. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups Topology

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K
local notation "j" => algebraMap K L
local notation "G" => PGL(Fin 2,L)

def conjugate (σ : GaloisAut K) : G →* G := ProjGenLinGroup.map σ.toRingHom

variable (p : Pair K)
abbrev Fiber := quarticInvariantFiber p.val.1 p.val.2
local notation "F" => Fiber p
local notation "S" => MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)
local notation "e" => geometricQuarticStabilizerTorsionEquiv p

def transport (f : F) : G := ProjGenLinGroup.mk (quarticTransport f)

theorem transport_spec (f : F) :
    op (transport p f) • (f.val.map j) = geometricCanonicalQuartic p := by
  rw [transport,quarticProjective_smul_mk,quarticTransport_spec,trivialQuartic_map]
  rfl

theorem conjugate_spec (f : F) (σ : GaloisAut K) :
    op (conjugate σ (transport p f)) • (f.val.map j) = geometricCanonicalQuartic p := by
  rw [transport,conjugate,ProjGenLinGroup.map_mk,quarticProjective_smul_mk]
  have h (x : BinaryQuartic K) : (x.map j).map σ.toRingHom = x.map j := by
    simp [BinaryQuartic.map,σ.commutes]
  have he := congrArg (fun x : BinaryQuartic L => x.map σ.toRingHom) (quarticTransport_spec f)
  rw [BinaryQuartic.map_transform,h,h,trivialQuartic_map] at he
  exact he

def diff (f : F) (σ : GaloisAut K) : S :=
  ⟨op ((transport p f)⁻¹ * conjugate σ (transport p f)), by
    rw [MulAction.mem_stabilizer_iff,op_mul,mul_smul,op_inv,
      ← transport_spec p f,inv_smul_smul,conjugate_spec,transport_spec]⟩

theorem diff_mul (f : F) (σ τ : GaloisAut K) :
    diff p f (σ*τ) = geometricQuarticStabilizerGalois p σ (diff p f τ) * diff p f σ := by
  apply Subtype.ext
  apply unop_injective
  change (transport p f)⁻¹ * conjugate (σ*τ) (transport p f) =
    ((transport p f)⁻¹ * conjugate σ (transport p f)) *
      conjugate σ ((transport p f)⁻¹ * conjugate τ (transport p f))
  have h : conjugate (σ*τ) (transport p f) = conjugate σ (conjugate τ (transport p f)) := by
    rw [transport,conjugate,conjugate,conjugate,
      ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
    rfl
  rw [h,map_mul,map_inv]
  group

theorem diff_lc (f : F) : IsLocallyConstant (diff p f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  let T := quarticTransport f
  have h : ∀ᶠ τ in 𝓝 σ, ∀ i k : Fin 2, τ (T.val i k) = σ (T.val i k) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun k =>
      (galoisEval_locallyConstant (T.val i k)).eventually_eq σ
  refine h.mono fun τ he => Subtype.ext ?_
  change op ((transport p f)⁻¹ * conjugate τ (transport p f)) =
    op ((transport p f)⁻¹ * conjugate σ (transport p f))
  rw [transport,conjugate,conjugate,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
  have ht : GeneralLinearGroup.map τ.toRingHom T = GeneralLinearGroup.map σ.toRingHom T := by
    apply Units.ext
    ext i k
    exact he i k
  rw [show GeneralLinearGroup.map τ.toRingHom (quarticTransport f) = _ from ht]

def cocycle (f : F) : TorsionCocycle (shortCurve p) 2 where
  val σ := (e (diff p f σ)).val
  locallyConstant := (diff_lc p f).comp (fun s => (e s).val)
  torsion σ := (e (diff p f σ)).property
  cocycle σ τ := by
    rw [diff_mul,geometricQuarticStabilizerTorsion_mul,
      geometricQuarticStabilizerTorsion_galois,add_comm]

def orbitClass (f : F) : TorsionH1 (shortCurve p) 2 :=
  Quotient.mk _ (cocycle p f)

/-- An equality in the quotient H¹ is precisely the assertion that the
two transporters differ by a rational element and a geometric stabilizer. -/
theorem fixed_iff (f h : F) (s : S) :
    projectiveLinearFixed (transport p h * s.val.unop * (transport p f)⁻¹) ↔
      ∀ σ, (cocycle p f).val σ =
        (cocycle p h).val σ + coboundary (shortCurve p) (e s).val σ := by
  apply forall_congr'
  intro σ
  have ha : (cocycle p f).val σ =
        (cocycle p h).val σ + coboundary (shortCurve p) (e s).val σ ↔
      diff p f σ * s = geometricQuarticStabilizerGalois p σ s * diff p h σ := by
    rw [← (e).injective.eq_iff,← Subtype.val_inj,geometricQuarticStabilizerTorsion_mul,
      geometricQuarticStabilizerTorsion_mul,geometricQuarticStabilizerTorsion_galois]
    change _ ↔ (cocycle p f).val σ + (e s).val =
      galoisPointMap (shortCurve p) σ (e s).val + (cocycle p h).val σ
    rw [coboundary,←add_sub_assoc,eq_sub_iff_add_eq,add_comm ((cocycle p h).val σ)]
  rw [ha,← Subtype.val_inj,← unop_injective.eq_iff]
  let a := transport p f
  let b := transport p h
  let u := s.val.unop
  let γ := conjugate σ
  change γ (b*u*a⁻¹) = b*u*a⁻¹ ↔ u*(a⁻¹*γ a) = b⁻¹*γ b*γ u
  have hi : Function.Injective (fun t : G => b⁻¹*t*γ a) :=
    fun _ _ heq => mul_left_cancel (mul_right_cancel heq)
  rw [map_mul,map_mul,map_inv,← hi.eq_iff]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  exact eq_comm

theorem orbitClass_eq_iff_fixed (f h : F) :
    orbitClass p f = orbitClass p h ↔
      ∃ s : S, projectiveLinearFixed (transport p h * s.val.unop * (transport p f)⁻¹) := by
  constructor
  · intro heq
    obtain ⟨Q,hQ,hc⟩ := Quotient.exact heq
    obtain ⟨s,hs⟩ := (e).surjective ⟨Q,hQ⟩
    exact ⟨s,(fixed_iff p f h s).mpr (by rw [hs]; exact hc)⟩
  · rintro ⟨s,hs⟩
    exact Quotient.sound ⟨(e s).val,(e s).property,(fixed_iff p f h s).mp hs⟩

theorem transport_back (f : F) :
    op (transport p f)⁻¹ • geometricCanonicalQuartic p = f.val.map j := by
  rw [op_inv,← transport_spec p f,inv_smul_smul]

theorem orbitClass_eq_iff (f h : F) :
    orbitClass p f = orbitClass p h ↔
      ∃ g : GL (Fin 2) K, h.val.transform g.val = f.val := by
  rw [orbitClass_eq_iff_fixed]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨q,hq⟩ := (projectiveLinear_fixed_iff_range _).mp hs
    obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective q
    rw [ProjGenLinGroup.map_mk] at hq
    refine ⟨g,BinaryQuartic.map_injective j ?_⟩
    change (h.val.transform g.val).map j = f.val.map j
    rw [BinaryQuartic.map_transform]
    change (h.val.map j).transform (GeneralLinearGroup.map j g).val = f.val.map j
    rw [←quarticProjective_smul_mk,hq,op_mul,op_mul,op_unop,mul_smul,mul_smul,
      transport_spec,s.property,transport_back]
  · rintro ⟨g,hg⟩
    let q := ProjGenLinGroup.map j (ProjGenLinGroup.mk g)
    have hq : op q • h.val.map j = f.val.map j := by
      rw [← hg,BinaryQuartic.map_transform]
      dsimp only [q]
      rw [ProjGenLinGroup.map_mk,quarticProjective_smul_mk]
      rfl
    let s : S := ⟨op ((transport p h)⁻¹*q*transport p f),by
      rw [MulAction.mem_stabilizer_iff,op_mul,op_mul,mul_smul,mul_smul,transport_back,hq,
        transport_spec]⟩
    refine ⟨s,?_⟩
    have he : transport p h * s.val.unop * (transport p f)⁻¹ = q := by
      change transport p h * ((transport p h)⁻¹*q*transport p f) * (transport p f)⁻¹ = q
      group
    rw [he]
    exact (projectiveLinear_fixed_iff_range _).mpr ⟨_,rfl⟩

def embedding (P : BinaryQuartic K → Prop) :
    QuarticRationalOrbitQuotient p.val.1 p.val.2 P ↪ TorsionH1 (shortCurve p) 2 where
  toFun := Quotient.lift (fun f => orbitClass p f.val)
    (fun f h he => ((orbitClass_eq_iff p h.val f.val).mpr he).symm)
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro f h he
    exact Quotient.sound ((orbitClass_eq_iff p h.val f.val).mp he.symm)


/-- The only obstruction on the rational invariant fiber is splitting
the image of the cocycle in PGL. No local or global splitting is assumed. -/
def Realizes (c : TorsionCocycle (shortCurve p) 2) (g : G) : Prop :=
  ∀ σ, ∃ t : S, t.val.unop = g⁻¹ * conjugate σ g ∧ (e t).val = c.val σ

theorem change_iff (f : F) (c : TorsionCocycle (shortCurve p) 2) (s : S) :
    Realizes p c (transport p f * s.val.unop) ↔
      ∀ σ, c.val σ = (cocycle p f).val σ + coboundary (shortCurve p) (e s).val σ := by
  apply forall_congr'
  intro σ
  let u := geometricQuarticStabilizerGalois p σ s * diff p f σ * s⁻¹
  have hu : u.val.unop = (transport p f * s.val.unop)⁻¹ *
      conjugate σ (transport p f * s.val.unop) := by
    change s.val.unop⁻¹ * ((transport p f)⁻¹ * conjugate σ (transport p f) * conjugate σ s.val.unop) = _
    rw [map_mul,_root_.mul_inv_rev]
    group
  have hs : (e s⁻¹).val = - (e s).val := by
    apply eq_neg_of_add_eq_zero_left
    rw [←geometricQuarticStabilizerTorsion_mul,inv_mul_cancel,geometricQuarticStabilizerTorsion_one]
  have he : (e u).val = (cocycle p f).val σ + coboundary (shortCurve p) (e s).val σ := by
    unfold u
    rw [geometricQuarticStabilizerTorsion_mul,
      geometricQuarticStabilizerTorsion_mul,geometricQuarticStabilizerTorsion_galois,hs]
    change _ + (cocycle p f).val σ + _ = _
    unfold coboundary
    abel
  constructor
  · rintro ⟨t,ht,ht'⟩
    have htu : t = u := Subtype.ext (unop_injective (ht.trans hu.symm))
    exact ht'.symm.trans (htu.symm ▸ he)
  · intro h
    exact ⟨u,hu,he.trans h.symm⟩

theorem class_iff_transport (f : F) (c : TorsionCocycle (shortCurve p) 2) :
    Quotient.mk (torsionCocycleSetoid (shortCurve p) 2) c = orbitClass p f ↔
      ∃ g : G, op g • (f.val.map j) = geometricCanonicalQuartic p ∧ Realizes p c g := by
  constructor
  · intro heq
    obtain ⟨Q,hQ,hc⟩ := Quotient.exact heq
    obtain ⟨s,hs⟩ := (e).surjective ⟨Q,hQ⟩
    refine ⟨transport p f * s.val.unop,?_,(change_iff p f c s).mpr (by rw [hs]; exact hc)⟩
    rw [op_mul,op_unop,mul_smul,transport_spec,s.property]
  · rintro ⟨g,hg,hc⟩
    let s : S := ⟨op ((transport p f)⁻¹*g),by
      rw [MulAction.mem_stabilizer_iff,op_mul,mul_smul,transport_back,hg]⟩
    have hs : transport p f * s.val.unop = g := mul_inv_cancel_left _ _
    exact Quotient.sound ⟨(e s).val,(e s).property,(change_iff p f c s).mp (by rw [hs]; exact hc)⟩

theorem fixed_quartic (x : BinaryQuartic L)
    (hx : ∀ σ : GaloisAut K, x.map σ.toRingHom = x) :
    ∃ y : BinaryQuartic K, y.map j = x := by
  have coord (w : L) (hw : ∀ σ : GaloisAut K, σ w = w) : ∃ a : K, j a = w :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed w).mpr hw
  obtain ⟨a,ha⟩ := coord x.a₀ (fun σ => congrArg BinaryQuartic.a₀ (hx σ))
  obtain ⟨b,hb⟩ := coord x.a₁ (fun σ => congrArg BinaryQuartic.a₁ (hx σ))
  obtain ⟨c,hc⟩ := coord x.a₂ (fun σ => congrArg BinaryQuartic.a₂ (hx σ))
  obtain ⟨d,hd⟩ := coord x.a₃ (fun σ => congrArg BinaryQuartic.a₃ (hx σ))
  obtain ⟨z,hz⟩ := coord x.a₄ (fun σ => congrArg BinaryQuartic.a₄ (hx σ))
  exact ⟨⟨a,b,c,d,z⟩,by simp [BinaryQuartic.map,ha,hb,hc,hd,hz]⟩

theorem split_descends (c : TorsionCocycle (shortCurve p) 2) (g : G)
    (h : Realizes p c g) : ∃ f : F, op g • (f.val.map j) = geometricCanonicalQuartic p := by
  let x := op g⁻¹ • geometricCanonicalQuartic p
  have hx (σ : GaloisAut K) : x.map σ.toRingHom = x := by
    have hmap (a : G) : (op a • geometricCanonicalQuartic p).map σ.toRingHom =
        op (conjugate σ a) • geometricCanonicalQuartic p := by
      obtain ⟨b,rfl⟩ := ProjGenLinGroup.mk_surjective a
      rw [conjugate,ProjGenLinGroup.map_mk,quarticProjective_smul_mk,quarticProjective_smul_mk,
        BinaryQuartic.map_transform]
      have hc : (geometricCanonicalQuartic p).map σ.toRingHom = geometricCanonicalQuartic p := by
        simp [geometricCanonicalQuartic,trivialQuartic_map,σ.commutes]
      rw [hc]
      rfl
    obtain ⟨t,ht,_⟩ := h σ
    have hh : conjugate σ g⁻¹ = t.val.unop⁻¹*g⁻¹ := by rw [ht,map_inv]; group
    dsimp only [x]
    rw [hmap,hh,op_mul,op_inv,op_inv,op_unop,mul_smul,inv_smul_eq_iff.mpr (Eq.symm t.property)]
  obtain ⟨y,hy⟩ := fixed_quartic x hx
  have hm : op g • y.map j = geometricCanonicalQuartic p := by
    rw [hy]
    dsimp only [x]
    rw [op_inv,smul_inv_smul]
  refine ⟨⟨y,?_⟩,hm⟩
  obtain ⟨a,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [quarticProjective_smul_mk] at hm
  have hn := (y.map j).normalized_transform a.val a.det_ne_zero
  rw [hm,BinaryQuartic.normalizedA_map,BinaryQuartic.normalizedB_map] at hn
  refine ⟨(algebraMap K L).injective (hn.1.symm.trans ?_),
    (algebraMap K L).injective (hn.2.1.symm.trans ?_),
    (y.map_nonsingular j).mp (hn.2.2.mp (geometricCanonicalQuartic_nonsingular p))⟩
  · rw [geometricCanonicalQuartic,BinaryQuartic.normalizedA,(trivialQuartic_invariants _ _).1]
    ring
  · rw [geometricCanonicalQuartic,BinaryQuartic.normalizedB,(trivialQuartic_invariants _ _).2]
    ring

theorem image_iff_split (c : TorsionCocycle (shortCurve p) 2) :
    Quotient.mk (torsionCocycleSetoid (shortCurve p) 2) c ∈ Set.range (orbitClass p) ↔
      ∃ g : G, Realizes p c g := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,_,hg⟩ := (class_iff_transport p f c).mp hf.symm
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,hf⟩ := split_descends p c g hg
    exact ⟨f,((class_iff_transport p f c).mpr ⟨g,hf,hg⟩).symm⟩


theorem class_zero_iff (f : F) :
    orbitClass p f = 0 ↔ f.val.projectiveRoots.Nonempty := by
  let t : F := ⟨trivialQuartic p.val.1 p.val.2,by
    refine ⟨?_,?_,pair_trivialQuartic_nonsingular p⟩
    · rw [BinaryQuartic.normalizedA,(trivialQuartic_invariants _ _).1]
      ring
    · rw [BinaryQuartic.normalizedB,(trivialQuartic_invariants _ _).2]
      ring⟩
  have ht : orbitClass p t = 0 := by
    symm
    apply (class_iff_transport p t 0).mpr
    refine ⟨1,?_,fun σ => ⟨1,by simp,geometricQuarticStabilizerTorsion_one p⟩⟩
    rw [op_one,one_smul]
    exact trivialQuartic_map j _ _
  rw [←ht,eq_comm,orbitClass_eq_iff]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨projectiveLineGLMap g (projectiveInfinity K),?_⟩
    rw [← BinaryQuartic.mem_projectiveRoots_transform,hg,BinaryQuartic.mem_projectiveRoots_infinity]
    rfl
  · rintro ⟨z,hz⟩
    have hr := (f.val.mem_projectiveRoots_mk z.rep z.rep_nonzero).mp (by rwa [z.mk_rep])
    have hn : z.rep 0 ≠ 0 ∨ z.rep 1 ≠ 0 := by
      by_contra! h
      exact z.rep_nonzero (by funext i; fin_cases i; exact h.1; exact h.2)
    obtain ⟨g,hg,he⟩ := f.val.rational_root_trivial f.property.2.2 _ _ hn hr
    rw [f.property.1,f.property.2.1] at he
    exact ⟨GeneralLinearGroup.mkOfDetNeZero g hg,he⟩

def SolubleAt {M : Type} [Field M] (φ : K →+* M) (x : BinaryQuartic K) : Prop :=
  ∃ a b w : M, (a ≠ 0 ∨ b ≠ 0) ∧ w^2 = (x.map φ).eval a b

def Soluble (x : BinaryQuartic K) : Prop :=
  (∀ v : FinitePrime K, SolubleAt (algebraMap K (v.adicCompletion K)) x) ∧
  (∀ v : NumberField.InfinitePlace K, SolubleAt (algebraMap K v.Completion) x)

def Eligible (x : BinaryQuartic K) := Soluble x ∧ ¬ x.projectiveRoots.Nonempty

abbrev SolubleOrbits := QuarticRationalOrbitQuotient p.val.1 p.val.2 Eligible

/-- Local solubility at every completion is equivalent to membership in the 2-Selmer group. -/
def LocalComparison : Prop :=
  ∀ f : F, Soluble f.val ↔ orbitClass p f ∈ selmerSubgroup (shortCurve p) 2

/-- Only Selmer cocycles need to split in PGL. -/
def SelmerSplit : Prop :=
  ∀ c : TorsionCocycle (shortCurve p) 2,
    cocycleClass c ∈ selmerSubgroup (shortCurve p) 2 → ∃ g : G, Realizes p c g

end SelmerRank.QuarticDescent
