import SelmerRank.RepresentationCentralBaseChange

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical MatrixGroups

namespace SelmerRank

variable {F : Type} [Field F]

section Scaling

variable (a b k : ℕ) (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0)

theorem matrixCentral_firstEntry_scale (hr : r=1)
    (u : Fˣ) (g : (matrixDetPair (F:=F) a b k).ker) (i j : Fin a) :
    (matrixCentralTorus a b k r s hdet u*g).val.1 i j =
      (u:F)*g.val.1 i j := by
  change ((GeneralLinearGroup.scalar (Fin a) (u^r)*g.val.1 : GL (Fin a) F):Matrix (Fin a) (Fin a) F) i j=_
  rw [hr,zpow_one]
  change ((GeneralLinearGroup.scalar _ u:GL (Fin a) F).val*g.val.1.val) i j=_
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]
  rfl

theorem matrixCentral_secondEntry_scale (hs : s=1)
    (u : Fˣ) (g : (matrixDetPair (F:=F) a b k).ker) (i j : Fin b) :
    (matrixCentralTorus a b k r s hdet u*g).val.2 i j =
      (u:F)*g.val.2 i j := by
  change ((GeneralLinearGroup.scalar (Fin b) (u^s)*g.val.2 : GL (Fin b) F):Matrix (Fin b) (Fin b) F) i j=_
  rw [hs,zpow_one]
  change ((GeneralLinearGroup.scalar _ u:GL (Fin b) F).val*g.val.2.val) i j=_
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]
  rfl

end Scaling

section FixedLift

variable (a b k : ℕ) (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0)

local notation "L" => AlgebraicClosure F
local notation "G" => MonoidHom.ker (matrixDetPair (F:=L) a b k)
local notation "Z" => matrixCentralTorus (F:=L) a b k r s hdet
local notation "Q" => matrixCentralQuotient (F:=L) a b k r s hdet

def matrixCentralFixed (q : Q) : Prop :=
  ∀ σ : GaloisAut F, matrixCentralQuotientMap a b k r s hdet σ.toRingHom q=q

/-- A central quotient class fixed by Galois has a Galois-fixed
representative whenever a weight-one nonzero entry can be normalized.
This is a direct descent in the matrix group. -/
theorem matrixCentralFixedLift_of_weight_one
    (q : Q) (hq : matrixCentralFixed a b k r s hdet q)
    (ev : G → L)
    (hev : ∀ σ : GaloisAut F, ∀ g : G, ev (matrixDetKernelMap a b k σ.toRingHom g)=σ (ev g))
    (hscale : ∀ u : Lˣ, ∀ g : G, ev (Z u*g)=(u:L)*ev g)
    (hn : ev q.out≠0) :
    ∃ g : G, QuotientGroup.mk' _ g=q ∧
      ∀ σ : GaloisAut F, matrixDetKernelMap a b k σ.toRingHom g=g := by
  let u := Units.mk0 (ev q.out) hn
  let g := Z u⁻¹*q.out
  have hentry : ev g=1 := by
    dsimp [g]
    rw [hscale]
    exact inv_mul_cancel₀ hn
  have hm : QuotientGroup.mk' (Z).range g=q := by
    unfold g
    rw [map_mul,show QuotientGroup.mk' (Z).range (Z u⁻¹)=1 from
      (QuotientGroup.eq_one_iff _).mpr ⟨u⁻¹,rfl⟩,one_mul]
    exact Quotient.out_eq q
  refine ⟨g,hm,?_⟩
  intro σ
  have hEq : QuotientGroup.mk' (Z).range (matrixDetKernelMap a b k σ.toRingHom g)=
      QuotientGroup.mk' (Z).range g := by
    rw [← matrixCentralQuotientMap_mk a b k r s hdet,hm,hq σ]
  obtain ⟨t,ht⟩ := (QuotientGroup.eq_iff_div_mem.mp hEq :
    matrixDetKernelMap a b k σ.toRingHom g/g ∈ (Z).range)
  have htg := eq_div_iff_mul_eq'.mp ht
  have hx := congrArg ev htg
  rw [hscale,hev,hentry,mul_one,map_one] at hx
  have ht₁ : t=1 := Units.ext hx
  rw [ht₁,map_one,one_mul] at htg
  exact htg.symm

theorem matrixCentralFixed_has_fixedRepresentative (ha : 0<a) (hb : 0<b) (h : r=1∨s=1)
    (q : Q) (hq : matrixCentralFixed a b k r s hdet q) :
    ∃ g : G, QuotientGroup.mk' _ g=q ∧
      ∀ σ : GaloisAut F, matrixDetKernelMap a b k σ.toRingHom g=g := by
  rcases h with hr|hs
  · let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
    obtain ⟨i,j,hij⟩ := generalLinear_exists_nonzero_entry q.out.val.1
    exact matrixCentralFixedLift_of_weight_one a b k r s hdet q hq
      (fun g=>g.val.1 i j) (fun σ g=>by
        rw [matrixDetKernelMap_apply,matrixPairMap]
        exact GeneralLinearGroup.map_apply _ _ _ _)
      (fun u g=>matrixCentral_firstEntry_scale a b k r s hdet hr u g i j) hij
  · let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
    obtain ⟨i,j,hij⟩ := generalLinear_exists_nonzero_entry q.out.val.2
    exact matrixCentralFixedLift_of_weight_one a b k r s hdet q hq
      (fun g=>g.val.2 i j) (fun σ g=>by
        rw [matrixDetKernelMap_apply,matrixPairMap]
        exact GeneralLinearGroup.map_apply _ _ _ _)
      (fun u g=>matrixCentral_secondEntry_scale a b k r s hdet hs u g i j) hij

end FixedLift

end SelmerRank
