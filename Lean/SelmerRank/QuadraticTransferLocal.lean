import SelmerRank.QuadraticTransferRepresentative

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
namespace QuadraticTransfer

variable {G J M N : Type} [Group G] [Group J] [AddCommGroup M] [AddCommGroup N]
variable (χ : G →* Multiplicative (ZMod 2)) (ρ : G →* AddMonoid.End M)
variable (r : J →* G) (η : J →* AddMonoid.End N) (e : M →+ N)
variable (he : ∀ g x, e (ρ (r g) x) = η g (e x))

def localKernelMap : (χ.comp r).ker →* χ.ker :=
  ((r.comp (χ.comp r).ker.subtype).codRestrict χ.ker (fun h => h.property))

theorem rep_map (u : J) (t : ZMod 2) :
    r (rep u t) = rep (r u) t := by
  by_cases h : t=0 <;> simp [rep,h]

variable (u : J) (hu : bit (χ.comp r) u=1)

theorem localFactor_map (g : J) (t : ZMod 2) :
    localKernelMap χ r (factor (χ.comp r) u hu g t) =
      factor χ (r u) hu (r g) t := by
  apply Subtype.ext
  change r ((rep u (bit (χ.comp r) g+t))⁻¹*g*rep u t) =
    (rep (r u) (bit χ (r g)+t))⁻¹*r g*rep (r u) t
  rw [map_mul,map_mul,map_inv,rep_map,rep_map]
  rfl

include he in
theorem transfer_local_nonsplit (c : χ.ker → M) (g : J) :
    e (transfer χ (r u) hu ρ c (r g)) =
      transfer (χ.comp r) u hu η (fun h => e (c (localKernelMap χ r h))) g := by
  unfold transfer
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← localFactor_map χ r u hu g t]
  change e (ρ (rep (r u) (bit (χ.comp r) g+t)) _) = _
  rw [← rep_map r u,he]

include he u hu in
/-- Nonsplit local descent: a coboundary on the local kernel is sent to
a coboundary by the global transfer, for any global representative. -/
theorem transfer_local_coboundary_nonsplit
    (τ : G) (hτ : bit χ τ=1)
    (c : χ.ker → M) (hc : ∀ a b : χ.ker, c (a*b)=c a+ρ a (c b))
    (Q : N) (hQ : ∀ h : (χ.comp r).ker, e (c (localKernelMap χ r h)) = η h Q-Q) :
    ∃ P : N, ∀ g : J, e (transfer χ τ hτ ρ c (r g)) = η g P-P := by
  let Z := ∑ t : ZMod 2, ρ (rep (r u) t) (c (repChange χ (r u) τ hu hτ t))
  refine ⟨(∑ t : ZMod 2, η (rep u t) Q)+e Z,fun g => ?_⟩
  rw [transfer_rep_change χ (r u) τ hu hτ ρ c hc, map_add,map_sub,
    transfer_local_nonsplit χ ρ r η e he u hu c g]
  simp_rw [hQ]
  erw [transfer_coboundary (χ.comp r) u hu η Q g]
  change _ + (e (ρ (r g) Z)-e Z) = _
  rw [he,map_add]
  abel

variable (τ : G) (hτ : bit χ τ=1)
variable (hs : ∀ g : J, bit χ (r g)=0)

include hs in
theorem splitFactor_zero (g : J) :
    factor χ τ hτ (r g) 0 = ⟨r g,hs g⟩ := by
  apply Subtype.ext
  change (rep τ (bit χ (r g)+0))⁻¹*r g*rep τ 0 = r g
  rw [hs,zero_add,rep_zero,inv_one,one_mul,mul_one]

include hs in
theorem splitFactor_one (g : J) :
    factor χ τ hτ (r g) 1 = ⟨τ⁻¹*r g*τ,by
      change bit χ _ = 0
      rw [bit_mul,bit_mul,bit_inv,hs,add_zero,neg_add_cancel]⟩ := by
  apply Subtype.ext
  change (rep τ (bit χ (r g)+1))⁻¹*r g*rep τ 1 = τ⁻¹*r g*τ
  rw [hs,zero_add,rep_one]

include hs in
/-- Split local descent: the two conjugate restrictions give the local
coboundary of the transfer. -/
theorem transfer_local_coboundary_split (c : χ.ker → M) (P Q : N)
    (hP : ∀ g : J, e (c ⟨r g,hs g⟩)=η g P-P)
    (hQ : ∀ g : J, e (ρ τ (c ⟨τ⁻¹*r g*τ,by
      change bit χ _=0
      rw [bit_mul,bit_mul,bit_inv,hs,add_zero,neg_add_cancel]⟩))=η g Q-Q) :
    ∀ g : J, e (transfer χ τ hτ ρ c (r g))=η g (P+Q)-(P+Q) := by
  intro g
  unfold transfer
  rw [zmodTwo_sum,hs,zero_add,zero_add,rep_zero,rep_one,map_one]
  rw [splitFactor_zero χ r τ hτ hs g,splitFactor_one χ r τ hτ hs g]
  change e (c ⟨r g,hs g⟩ + ρ τ (c _)) = _
  rw [map_add,hP,hQ,map_add]
  abel

end QuadraticTransfer
end SelmerRank
