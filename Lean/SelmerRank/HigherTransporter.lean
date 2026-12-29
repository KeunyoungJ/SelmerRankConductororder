import SelmerRank.HigherRetainedSelmer
import SelmerRank.CocycleFields

/-! Transporters from the fixed geometric section. The stabilizer
identification and its Galois compatibility suffice for injectivity
on rational orbits and for triviality of the rational stabilizer. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel

variable {K : Type} [Field K] {W : WeierstrassCurve K} {m : ℕ}
    {G₀ G V₀ V : Type} [Group G₀] [Group G] [MulAction G₀ V₀] [MulAction G V]

def torsionAdd (P Q : GeometricTorsion W m) : GeometricTorsion W m :=
  ⟨P.val+Q.val,by rw [nsmul_add,P.property,Q.property,add_zero]⟩

structure TranslationData (W : WeierstrassCurve K) (m : ℕ)
    (G₀ G V₀ V : Type) [Group G₀] [Group G] [MulAction G₀ V₀] [MulAction G V] where
  j : G₀ →* G
  inj : Function.Injective j
  base : V₀ → V
  equivariant : ∀ g x, base (g • x) = j g • base x
  γ : GaloisAut K → G →* G
  fixed : ∀ σ g, γ σ (j g) = j g
  v : V
  ρ : GeometricTorsion W m ≃ MulAction.stabilizer G v
  add : ∀ P Q, (ρ (torsionAdd P Q)).val = (ρ P).val * (ρ Q).val
  galois : ∀ σ P, γ σ (ρ P).val = (ρ ⟨galoisPointMap W σ P.val,
    by rw [←map_nsmul,P.property,map_zero]⟩).val

variable (D : TranslationData W m G₀ G V₀ V)

def Transporter (c : TorsionCocycle W m) (x : V₀) (t : G) : Prop :=
  t • D.v = D.base x ∧ ∀ σ, D.γ σ t = t * (D.ρ ⟨c.val σ,c.torsion σ⟩).val

theorem translation_one : (D.ρ (torsionZero W m)).val = 1 := by
  have h := D.add (torsionZero W m) (torsionZero W m)
  rw [show torsionAdd (torsionZero W m) (torsionZero W m) = torsionZero W m from
    Subtype.ext (zero_add _)] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem transporter_difference {c d : TorsionCocycle W m} {x y : V₀} {t u : G}
    (ht : Transporter D c x t) (hu : Transporter D d y u)
    (g : G₀) (hg : g • x = y) :
    ∃ P : GeometricTorsion W m, (D.ρ P).val = u⁻¹ * D.j g * t ∧
      ∀ σ, c.val σ = d.val σ + coboundary W P.val σ := by
  let s : MulAction.stabilizer G D.v := ⟨u⁻¹ * D.j g * t,by
    change (u⁻¹ * D.j g * t) • D.v = D.v
    rw [mul_smul,mul_smul,ht.1,←D.equivariant,hg,←hu.1,inv_smul_smul]⟩
  let P := D.ρ.symm s
  have hp : (D.ρ P).val = u⁻¹ * D.j g * t :=
    congrArg Subtype.val (D.ρ.apply_symm_apply s)
  refine ⟨P,hp,fun σ => ?_⟩
  let Q : GeometricTorsion W m := ⟨galoisPointMap W σ P.val,
    by rw [←map_nsmul,P.property,map_zero]⟩
  have hq : (D.ρ Q).val = (D.ρ ⟨d.val σ,d.torsion σ⟩).val⁻¹ *
      (D.ρ P).val * (D.ρ ⟨c.val σ,c.torsion σ⟩).val := by
    rw [←D.galois σ P,hp,map_mul,map_mul,map_inv,D.fixed,hu.2,ht.2]
    group
  have he : torsionAdd ⟨d.val σ,d.torsion σ⟩ Q =
      torsionAdd P ⟨c.val σ,c.torsion σ⟩ := by
    apply D.ρ.injective
    apply Subtype.ext
    rw [D.add,D.add,hq]
    group
  have hv : d.val σ + galoisPointMap W σ P.val = P.val + c.val σ := congrArg Subtype.val he
  rw [coboundary]
  rw [←add_sub_assoc,hv]
  abel

theorem transporter_class {c d : TorsionCocycle W m} {x y : V₀} {t u : G}
    (ht : Transporter D c x t) (hu : Transporter D d y u)
    (g : G₀) (hg : g • x = y) : cocycleClass c = cocycleClass d := by
  obtain ⟨P,_,h⟩ := transporter_difference D ht hu g hg
  exact Quotient.sound ⟨P.val,P.property,h⟩

theorem transporter_stabilizer [CharZero K] {c : TorsionCocycle W m} {x : V₀} {t : G}
    (ht : Transporter D c x t) (htor : ∀ P : W.toAffine.Point, m • P = 0 → P = 0) :
    Nat.card (MulAction.stabilizer G₀ x) = 1 := by
  let : Unique (MulAction.stabilizer G₀ x) := ⟨⟨1⟩,fun g => by
    obtain ⟨P,hp,h⟩ := transporter_difference D ht ht g.val g.property
    obtain ⟨R,hR⟩ := (rationalPointMap_range_iff_fixed W P.val).mpr fun σ =>
      sub_eq_zero.mp (by rw [←coboundary]; exact (add_eq_left.mp (h σ).symm))
    have hzero : P = torsionZero W m := by
      have hr : m • R = 0 := by
        apply (rationalPointMap_injective W)
        rw [map_nsmul,hR,P.property,map_zero]
      apply Subtype.ext
      rw [←hR,htor R hr,map_zero]
      rfl
    rw [hzero,translation_one] at hp
    apply Subtype.ext
    apply D.inj
    change D.j g.val = D.j 1
    rw [map_one]
    calc
      D.j g.val = t * (t⁻¹ * D.j g.val * t) * t⁻¹ := by group
      _ = 1 := by rw [←hp]; group⟩
  exact Nat.card_unique

theorem transporter_back {c d : TorsionCocycle W m} {x y : V₀} {t u : G}
    (ht : Transporter D c x t) (hu : Transporter D d y u)
    (hb : Function.Injective D.base)
    (hfixed : ∀ s, (∀ σ, D.γ σ s = s) → s ∈ Set.range D.j)
    (P : GeometricTorsion W m) (hp : ∀ σ, c.val σ = d.val σ + coboundary W P.val σ) :
    ∃! g : G₀, g • x = y ∧ (D.ρ P).val = u⁻¹ * D.j g * t := by
  have hs : ∀ σ, D.γ σ (u * (D.ρ P).val * t⁻¹) = u * (D.ρ P).val * t⁻¹ := by
    intro σ
    let Q : GeometricTorsion W m := ⟨galoisPointMap W σ P.val,
      by rw [←map_nsmul,P.property,map_zero]⟩
    have h : torsionAdd ⟨d.val σ,d.torsion σ⟩ Q = torsionAdd P ⟨c.val σ,c.torsion σ⟩ := by
      apply Subtype.ext
      change d.val σ + galoisPointMap W σ P.val = P.val + c.val σ
      rw [hp,coboundary]
      abel
    have he := congrArg (fun z => (D.ρ z).val) h
    rw [D.add,D.add] at he
    rw [map_mul,map_mul,map_inv,hu.2,D.galois,ht.2,mul_assoc u,he]
    group
  obtain ⟨g,hg⟩ := hfixed _ hs
  refine ⟨g,⟨hb ?_,?_⟩,fun r hr => D.inj ?_⟩
  · rw [D.equivariant,hg,←ht.1,←hu.1,mul_smul,inv_smul_smul,mul_smul]
    rw [show (D.ρ P).val • D.v = D.v from (D.ρ P).property]
  · rw [hg]
    group
  · rw [hg,hr.2]
    group


end SelmerRank.HigherSiegel
