import SelmerRank.RepresentationCentralDescent

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup
open scoped Classical MatrixGroups

namespace SelmerRank

variable {F : Type} [Field F] [CharZero F]
local notation "L" => AlgebraicClosure F
local notation "j" => algebraMap F L

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

omit [CharZero F] [Nonempty n] in
theorem generalLinear_right_scalar_entry (u : Fˣ) (g : GL n F) (i j' : n) :
    ((g*GeneralLinearGroup.scalar n u : GL n F):Matrix n n F) i j'=(u:F)*g i j' := by
  change (g.val*(GeneralLinearGroup.scalar n u).val) i j'=_
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,← Matrix.smul_eq_mul_diagonal]
  rfl

def projectiveLinearFixed (q : PGL(n,L)) : Prop :=
  ∀ σ : GaloisAut F, ProjGenLinGroup.map σ.toRingHom q=q

omit [CharZero F] in
theorem projectiveLinearFixed_has_representative (q : PGL(n,L))
    (hq : projectiveLinearFixed q) :
    ∃ g : GL n L, ProjGenLinGroup.mk g=q ∧
      ∀ σ : GaloisAut F, GeneralLinearGroup.map σ.toRingHom g=g := by
  obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective q
  obtain ⟨i,j',hij⟩ := generalLinear_exists_nonzero_entry A
  let u := Units.mk0 (A i j') hij
  let g := A*GeneralLinearGroup.scalar n u⁻¹
  have he : g i j'=1 := by
    unfold g
    rw [generalLinear_right_scalar_entry]
    exact inv_mul_cancel₀ hij
  have hg : ProjGenLinGroup.mk g=q := by
    unfold g
    rw [map_mul,mk_scalar,mul_one,hA]
  refine ⟨g,hg,?_⟩
  intro σ
  have h : ProjGenLinGroup.mk (GeneralLinearGroup.map σ.toRingHom g)=ProjGenLinGroup.mk g := by
    rw [← ProjGenLinGroup.map_mk,hg,hq σ]
  obtain ⟨t,ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  have hentry := congrArg (fun x : GL n L=>x i j') ht
  rw [generalLinear_right_scalar_entry,GeneralLinearGroup.map_apply,he,map_one,mul_one] at hentry
  have ht₁ : t=1 := Units.ext hentry
  rw [ht₁,map_one,mul_one] at ht
  exact ht

/-- The rational projective linear group is the set of fixed
geometric projective matrix classes. -/
theorem projectiveLinear_fixed_iff_range (q : PGL(n,L)) :
    projectiveLinearFixed q ↔ q∈(ProjGenLinGroup.map j).range := by
  constructor
  · intro hq
    obtain ⟨g,hg,hfix⟩ := projectiveLinearFixed_has_representative q hq
    obtain ⟨g₀,hg₀⟩ := generalLinear_fixed_descends g hfix
    exact ⟨ProjGenLinGroup.mk g₀,by rw [ProjGenLinGroup.map_mk,hg₀,hg]⟩
  · rintro ⟨q₀,rfl⟩
    obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective q₀
    intro σ
    rw [ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
    congr 1
    apply Units.ext
    ext i j'
    change σ (algebraMap F L (g i j'))=algebraMap F L (g i j')
    exact σ.commutes _

omit [CharZero F] in
theorem projectiveLinear_base_injective :
    Function.Injective (ProjGenLinGroup.map (n:=n) j) := by
  intro q q' he
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective q
  obtain ⟨B,rfl⟩ := ProjGenLinGroup.mk_surjective q'
  rw [ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk] at he
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  obtain ⟨i,j',hij⟩ := generalLinear_exists_nonzero_entry A
  let t := B i j'/A i j'
  have hentry := congrArg (fun g : GL n L => g i j') hu
  rw [generalLinear_right_scalar_entry,GeneralLinearGroup.map_apply,GeneralLinearGroup.map_apply] at hentry
  have ht : algebraMap F L t=(u:L) := by
    dsimp [t]
    rw [map_div₀]
    exact (div_eq_iff ((map_ne_zero _).mpr hij)).mpr hentry.symm
  have ht₀ : t≠0 := by intro hz; rw [hz,map_zero] at ht; exact u.ne_zero ht.symm
  let t₀ := Units.mk0 t ht₀
  have htu : Units.map (algebraMap F L) t₀=u := Units.ext ht
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨t₀,generalLinear_map_injective j ?_⟩
  rw [map_mul,GeneralLinearGroup.map_scalar,htu,hu]

def projectiveLinearFixedEquiv : PGL(n,F) ≃ {q : PGL(n,L) // projectiveLinearFixed q} :=
  Equiv.ofBijective (fun q => ⟨ProjGenLinGroup.map j q,
      (projectiveLinear_fixed_iff_range _).mpr ⟨q,rfl⟩⟩)
    ⟨fun _ _ he => projectiveLinear_base_injective (congrArg Subtype.val he),
      fun q=>by
        obtain ⟨q₀,hq⟩ := (projectiveLinear_fixed_iff_range q.val).mp q.property
        exact ⟨q₀,Subtype.ext hq⟩⟩

end SelmerRank
