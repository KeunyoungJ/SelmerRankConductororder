import SelmerRank.HigherOrrBandData
import SelmerRank.HigherOrrRational

/-! Products of two single-block reductions preserve the order of
the two lattice elements and their common compact phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups Pointwise
namespace SelmerRank.HigherSiegel
open HigherUnipotent CubicWeilFinite
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {m n k s r : ℕ} {L : Type} [Group L] {a b : ℤ}
    (h : ((m+1:ℕ):ℤ)*k*a+((n+1:ℕ):ℤ)*b=0)
local notation "H" => (fun v : InfinitePlace K => Ker (InfinitePlace.Completion v) (m+1) (n+1) k ⧸ Center (InfinitePlace.Completion v) h)
local notation "π" => (fun v : InfinitePlace K => MonoidHom.comp
  (QuotientGroup.mk' (Center (InfinitePlace.Completion v) h)) (dualKer (m+1) (n+1) k))
local notation "Q" => Ker K (m+1) (n+1) k ⧸ Center K h

omit [NumberField K] in
theorem block_map_det (x : GL (Fin (m+1)) K)
    (hx : GeneralLinearGroup.det x = 1) (v : InfinitePlace K) :
    GeneralLinearGroup.det (blockMap K m x v) = 1 := by
  apply Units.ext
  change ((algebraMap K v.Completion).mapMatrix x.val).det = _
  rw [←RingHom.map_det,show x.val.det = 1 from congrArg Units.val hx,map_one]
  rfl

theorem orr_product (O : OrrBlock K m s) (P : OrrBlock K n s)
    (hs : m+1 ∣ s) (ht : n+1 ∣ s)
    (u : (Fin r → ℕ) → Fin m → ℕ) (w : (Fin r → ℕ) → Fin n → ℕ)
    (t : (Fin r → ℕ) → ∀ v, H v)
    (hu : ∀ x y, ∃ i, u i = x ∧ w i = y)
    (he : ∀ j v, t j v = π v (make (torus v s (u j)) (torus v s (w j))
      (torus_det _ _ hs _) (torus_det _ _ ht _)))
    (hn : ∀ v : InfinitePlace K, ∀ (x : Ker v.Completion (m+1) (n+1) k), ∃ t : v.Completionˣ,
      let y := x * matrixCentralTorus _ _ _ _ _ h t
      ‖y.val.1.val.det‖ = 1 ∧ ‖y.val.2.val.det‖ = 1)
    (δ : Q →* (∀ v, H v) × L) (U : Subgroup L)
    (hδ : ∀ g v, WeilBeta.arch δ g v = matrixCentralQuotientMap _ _ _ _ _ h (algebraMap K v.Completion) g)
    (hU : ∀ x y hx hy, Arrow 1 1 x → Arrow 1 1 y → WeilBeta.finite δ (orrRational h x y hx hy) ∈ U) :
    ∃ (B : BandData (∀ v, H v) t) (D : Finset Q),
      B.P = orrLower h ∧ ∀ g, ∃ γ, WeilBeta.finite δ γ ∈ U ∧ ∃ d ∈ D, ∃ i, ∃ z ∈ band B i,
        g = WeilBeta.arch δ γ * (WeilBeta.arch δ d * z) := by
  obtain ⟨B,hP,hC,hΩ⟩ := orr_band h O P hs ht u w t he
  let R (d : O.D × P.D) := orrRational h d.1.val d.2.val
    (O.rational _ d.1.property) (P.rational _ d.2.property)
  refine ⟨B,Finset.univ.image R,hP,fun g => ?_⟩
  obtain ⟨x,y,hx,hy,c,hc,eg⟩ := orr_representative h O P g hn
  obtain ⟨γ,hγ,dγ,d,hd,r₁,hr₁,i,c₁,hc₁,dc₁,e₁⟩ := residual_cover O x hx
  obtain ⟨η,hη,dη,e,he',r₂,hr₂,j,c₂,hc₂,dc₂,e₂⟩ := residual_cover P y hy
  obtain ⟨l,hl,hl'⟩ := hu i j
  let z := fun v => π v (make _ _ (residual_lower O hs r₁ hr₁ v).2 (residual_lower P ht r₂ hr₂ v).2)
  let q := fun v => π v (make _ _ (dc₁ v) (dc₂ v) * c v)
  have hz : z ∈ B.Ω := by
    rw [hΩ]
    exact ⟨r₁,hr₁,r₂,hr₂,_,_,fun v => rfl⟩
  have hq : q ∈ B.C := by
    rw [hC]
    intro v _
    refine ⟨make _ _ (dc₁ v) (dc₂ v) * c v,?_,rfl⟩
    change c₁ v * (c v).val.1 ∈ O.C v ∧ c₂ v * (c v).val.2 ∈ P.C v
    exact ⟨(O.C v).mul_mem (hc₁ v) (hc v).1,(P.C v).mul_mem (hc₂ v) (hc v).2⟩
  refine ⟨_,hU γ η dγ dη hγ hη,_,Finset.mem_image.mpr ⟨(⟨d,hd⟩,⟨e,he'⟩),Finset.mem_univ _,rfl⟩,
    l,z*t l*q,mem_siegelBand.mpr ⟨z,hz,q,hq,rfl⟩,?_⟩
  funext v
  rw [eg,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,he,hl,hl',hδ,hδ]
  unfold R z q
  rw [orr_rational_arch h _ _ _ _ v (block_map_det _ dγ v) (block_map_det _ dη v),
    orr_rational_arch h _ _ _ _ v (block_map_det _ (O.rational d hd) v) (block_map_det _ (P.rational e he') v)]
  simp only [←map_mul]
  apply congrArg (π v)
  apply Subtype.ext
  apply Prod.ext
  · change x v * (c v).val.1 = _
    simp only [e₁,Pi.mul_apply,Subgroup.coe_mul,Prod.fst_mul,make,mul_assoc]
  · change y v * (c v).val.2 = _
    simp only [e₂,Pi.mul_apply,Subgroup.coe_mul,Prod.snd_mul,make,mul_assoc]
end SelmerRank.HigherSiegel
