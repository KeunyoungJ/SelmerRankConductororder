import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.MeasureTheory.Measure.Prod

/-! Exact right quotient selectors in an extension of groups.
No equivariance or multiplicativity of the chosen section is required. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option Elab.async false
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace SelmerRank.WeilExtension
variable {N G Q N' G' Q' : Type}
  [Group N] [Group G] [Group Q] [Group N'] [Group G'] [Group Q']

def RightDomain (δ : N →* N') (U : Set N') :=
  ∀ x : N', ∃! n : N, x * δ n ∈ U

def combine (i : N' →* G') (s : Q' → G') (z : Q' × N') := s z.1 * i z.2

theorem combine_proj (i : N' →* G') (p : G' →* Q') (e : p.ker = i.range)
    (s : Q' → G') (hs : ∀ x, p (s x) = x) (z : Q' × N') :
    p (combine i s z) = z.1 := by
  have h : p (i z.2) = 1 := MonoidHom.mem_ker.mp (by rw [e]; exact ⟨_,rfl⟩)
  rw [combine,map_mul,h,mul_one,hs]

theorem combine_bijective (i : N' →* G') (p : G' →* Q') (e : p.ker = i.range)
    (hi : Function.Injective i) (s : Q' → G') (hs : ∀ x, p (s x) = x) :
    Function.Bijective (combine i s) := by
  constructor
  · rintro ⟨x,t⟩ ⟨y,u⟩ h
    have h' := congrArg p h
    rw [combine_proj i p e s hs,combine_proj i p e s hs] at h'
    change x = y at h'
    subst y
    exact Prod.ext rfl (hi (mul_left_cancel (show s x * i t = s x * i u from h)))
  · intro h
    have hm : (s (p h))⁻¹ * h ∈ i.range := by
      rw [← e,MonoidHom.mem_ker,map_mul,map_inv,hs,inv_mul_cancel]
    obtain ⟨t,ht⟩ := hm
    exact ⟨(p h,t),by change s (p h) * i t = h; rw [ht,mul_inv_cancel_left]⟩

theorem right_domain
    (i : N →* G) (p : G →* Q) (e : p.ker = i.range) (hp : Function.Surjective p)
    (i' : N' →* G') (p' : G' →* Q') (e' : p'.ker = i'.range) (hi' : Function.Injective i')
    (δN : N →* N') (δG : G →* G') (δQ : Q →* Q')
    (hi : ∀ n, δG (i n) = i' (δN n)) (hc : ∀ g, p' (δG g) = δQ (p g))
    (s : Q' → G') (hs : ∀ x, p' (s x) = x)
    {U : Set N'} {V : Set Q'} (hU : RightDomain δN U) (hV : RightDomain δQ V) :
    RightDomain δG (combine i' s '' (V ×ˢ U)) := by
  intro z
  have hb := combine_bijective i' p' e' hi' s hs
  obtain ⟨q,hq,hqu⟩ := hV (p' z)
  obtain ⟨g,rfl⟩ := hp q
  obtain ⟨⟨x,t⟩,ht⟩ := hb.2 (z * δG g)
  have hx : x = p' z * δQ (p g) := by
    have h := congrArg p' ht
    rw [combine_proj i' p' e' s hs,map_mul,hc] at h
    exact h
  obtain ⟨n,hn,hnu⟩ := hU t
  have hz (m : N) : combine i' s (x,t * δN m) = z * δG (g * i m) := by
    change s x * i' t = z * δG g at ht
    change s x * i' (t * δN m) = _
    rw [map_mul,map_mul,hi,← mul_assoc,ht,mul_assoc]
  refine ⟨g * i n,⟨(x,t * δN n),⟨hx.symm ▸ hq,hn⟩,hz n⟩,?_⟩
  rintro b ⟨⟨y,u⟩,hmem,hbe⟩
  have hy : y = p' z * δQ (p b) := by
    have h := congrArg p' hbe
    rw [combine_proj i' p' e' s hs,map_mul,hc] at h
    exact h
  have he : p b = p g := hqu (p b) (by change p' z * δQ (p b) ∈ V; rw [← hy]; exact hmem.1)
  have hk : g⁻¹*b ∈ i.range := by rw [← e,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  obtain ⟨m,hm⟩ := hk
  have he' : b = g * i m := by rw [hm,mul_inv_cancel_left]
  rw [he'] at hbe
  have hu : u = t * δN m := congrArg Prod.snd (hb.1 (hbe.trans (hz m).symm))
  have hmn := hnu m (by change t * δN m ∈ U; rw [← hu]; exact hmem.2)
  rw [he',hmn]


section Measures
variable [MeasurableSpace N'] [MeasurableSpace G'] [MeasurableSpace Q']

/-- Every measurable cut of a product selector can be integrated directly
against the base and fiber. The hypotheses concern the whole group measure. -/
theorem cut_mass (i : N' →* G') (p : G' →* Q') (e : p.ker = i.range)
    (hi : Function.Injective i) (s : Q' → G') (hs : ∀ x, p (s x) = x)
    (μ : Measure Q') (ν : Measure N') (ρ : Measure G')
    (hρ : MeasurePreserving (combine i s) (μ.prod ν) ρ)
    (V : Set Q') (U : Set N') (hD : MeasurableSet (combine i s '' (V ×ˢ U)))
    {T : Set G'} (hT : MeasurableSet T) :
    ρ ((combine i s '' (V ×ˢ U)) ∩ T) = μ.prod ν ((V ×ˢ U) ∩ combine i s ⁻¹' T) := by
  have hb := (combine_bijective i p e hi s hs).1
  rw [← hρ.map_eq,Measure.map_apply hρ.measurable (hD.inter hT),preimage_inter,
    Set.preimage_image_eq _ hb]

theorem product_mass (i : N' →* G') (p : G' →* Q') (e : p.ker = i.range)
    (hi : Function.Injective i) (s : Q' → G') (hs : ∀ x, p (s x) = x)
    (μ : Measure Q') (ν : Measure N') [SFinite ν] (ρ : Measure G')
    (hρ : MeasurePreserving (combine i s) (μ.prod ν) ρ)
    (V : Set Q') (U : Set N') (hD : MeasurableSet (combine i s '' (V ×ˢ U))) :
    ρ (combine i s '' (V ×ˢ U)) = μ V * ν U := by
  simpa only [preimage_univ,inter_univ,Measure.prod_prod] using
    cut_mass i p e hi s hs μ ν ρ hρ V U hD MeasurableSet.univ

end Measures

end SelmerRank.WeilExtension
