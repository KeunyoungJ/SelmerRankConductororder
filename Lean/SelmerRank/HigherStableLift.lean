import SelmerRank.HigherStableLine

/-! A stable line makes the normalized determinant-kernel lift
locally constant and compatible with the cocycle product. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
open Matrix
open scoped Classical MatrixGroups Topology
namespace SelmerRank.HigherSiegel
open CubicAbsoluteDescent
variable {K : Type} [Field K] [CharZero K]
variable (a b k : ℕ) (r s : ℤ) (hd : (a:ℤ)*k*r+(b:ℤ)*s=0)
local notation "L" => AlgebraicClosure K
local notation "N" => MonoidHom.ker (matrixDetPair (F:=L) a b k)
local notation "G" => matrixCentralQuotient (F:=L) a b k r s hd
local notation "π" => QuotientGroup.mk' (MonoidHom.range (matrixCentralTorus a b k r s hd))
local notation "γ" σ => matrixDetKernelMap a b k (RingEquiv.toRingHom (AlgEquiv.toRingEquiv σ))
local notation "δ" σ => matrixCentralQuotientMap a b k r s hd (RingEquiv.toRingHom (AlgEquiv.toRingEquiv σ))

omit [CharZero K] in
theorem normalized_lift (e f : ℤ) (hw : (a:ℤ)*r*e+s*f=1)
    (c : GaloisAut K → G) (hc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ*τ) = c σ * (δ σ) (c τ))
    (h : StableLine b (secondProjective a b k r s hd ∘ c)) :
    ∃ z : GaloisAut K → N, IsLocallyConstant z ∧
      (∀ σ τ, z (σ*τ) = z σ * (γ σ) (z τ)) ∧ ∀ σ, π (z σ) = c σ := by
  obtain ⟨x,hx,h⟩ := h
  have he (σ : GaloisAut K) : ∃ p : N, π p = c σ ∧ NormalizedLine a b k e f x (σ.toRingHom ∘ x) p :=
    normalized_exists a b k r s hd e f _ _ _ (h σ) hw
  choose z hz hn using he
  refine ⟨z,?_,?_,hz⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hc.eventually_eq σ,(eval_lc x).eventually_eq σ] with τ hτ h'
    exact normalized_unique a b k r s hd e f x _ hx _ _ (by rw [hz,hz,hτ]) (hn τ)
      (by rw [show τ.toRingHom ∘ x = σ.toRingHom ∘ x from h']; exact hn σ) hw
  · intro σ τ
    refine normalized_unique a b k r s hd e f x ((σ*τ).toRingHom ∘ x) hx _ _ ?_ (hn _) ?_ hw
    · rw [hz,hm,map_mul,hz,←matrixCentralQuotientMap_mk,hz]
    · have hσ := normalized_map a b k e f σ.toRingHom x _ _ (hn τ)
      exact normalized_mul a b k e f _ _ _ _ _ (hn σ) hσ

theorem pair_hilbert90 (z : GaloisAut K → N) (hl : IsLocallyConstant z)
    (hm : ∀ σ τ, z (σ*τ) = z σ * (γ σ) (z τ)) :
    ∃ g : GL (Fin a) L × GL (Fin b) L, ∀ σ : GaloisAut K,
      g⁻¹ * matrixPairMap a b σ.toRingHom g = (z σ).val := by
  obtain ⟨A,hA⟩ := hilbert90 (fun σ => (z σ).val.1) (hl.comp (fun y => y.val.1))
    (fun σ τ => congrArg (fun y : N => y.val.1) (hm σ τ))
  obtain ⟨B,hB⟩ := hilbert90 (fun σ => (z σ).val.2) (hl.comp (fun y => y.val.2))
    (fun σ τ => congrArg (fun y : N => y.val.2) (hm σ τ))
  exact ⟨(A,B),fun σ => Prod.ext (hA σ) (hB σ)⟩

theorem pair_correct (hb : 0 < b) (z : GaloisAut K → N)
    (g : GL (Fin a) L × GL (Fin b) L)
    (hg : ∀ σ : GaloisAut K, g⁻¹ * matrixPairMap a b σ.toRingHom g = (z σ).val) :
    ∃ t : N, ∀ σ : GaloisAut K, (γ σ) t = t * z σ := by
  let u := matrixDetPair a b k g
  have hu (σ : GaloisAut K) : σ (u:L) = (u:L) := by
    have he := congrArg (matrixDetPair a b k) (hg σ)
    rw [map_mul,map_inv,matrixDetPair_map,show matrixDetPair a b k (z σ).val = 1 from (z σ).property] at he
    exact congrArg Units.val (inv_mul_eq_one.mp he).symm
  obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (u:L)).mpr hu
  have h₀ : v ≠ 0 := fun h => u.ne_zero (by rw [←hv,h,map_zero])
  obtain ⟨y,hy⟩ := matrixDetPair_surjective a b k hb (Units.mk0 v h₀)
  let Y := matrixPairMap a b (algebraMap K L) y
  have hy' : matrixDetPair a b k Y = u := by
    rw [show Y = _ from rfl,matrixDetPair_map,hy]
    exact Units.ext hv
  have hfix (σ : GaloisAut K) : matrixPairMap a b σ.toRingHom Y = Y := by
    apply Prod.ext
    · apply Units.ext
      ext i j
      exact σ.commutes _
    · apply Units.ext
      ext i j
      exact σ.commutes _
  refine ⟨⟨Y⁻¹*g,?_⟩,fun σ => ?_⟩
  · change matrixDetPair a b k _ = 1
    rw [map_mul,map_inv,hy',inv_mul_cancel]
  · apply Subtype.ext
    change matrixPairMap a b σ.toRingHom (Y⁻¹*g) = Y⁻¹*g*(z σ).val
    rw [map_mul,map_inv,hfix,←hg,mul_assoc,mul_inv_cancel_left]

theorem central_split (hb : 0 < b) (e f : ℤ) (hw : (a:ℤ)*r*e+s*f=1)
    (c : GaloisAut K → G) (hc : IsLocallyConstant c)
    (hm : ∀ σ τ, c (σ*τ) = c σ * (δ σ) (c τ))
    (h : StableLine b (secondProjective a b k r s hd ∘ c)) :
    ∃ t : G, ∀ σ : GaloisAut K, (δ σ) t = t * c σ := by
  obtain ⟨z,hl,hz,hq⟩ := normalized_lift a b k r s hd e f hw c hc hm h
  obtain ⟨g,hg⟩ := pair_hilbert90 a b k z hl hz
  obtain ⟨t,ht⟩ := pair_correct a b k hb z g hg
  exact ⟨π t,fun σ => by rw [matrixCentralQuotientMap_mk,ht,map_mul,hq]⟩

end SelmerRank.HigherSiegel
