import SelmerRank.HigherOrrBand

/-! The two one-block choices determine the Siegel band in the
actual quotient, with the prescribed order of simple roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups Pointwise
namespace SelmerRank.HigherSiegel
open HigherUnipotent
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {m n k s r : ℕ} {a b : ℤ}
    (h : ((m+1:ℕ):ℤ)*k*a+((n+1:ℕ):ℤ)*b=0)
local notation "H" => (fun v : InfinitePlace K => Ker (InfinitePlace.Completion v) (m+1) (n+1) k ⧸ Center (InfinitePlace.Completion v) h)
local notation "π" => (fun v : InfinitePlace K => MonoidHom.comp
  (QuotientGroup.mk' (Center (InfinitePlace.Completion v) h)) (dualKer (m+1) (n+1) k))

theorem orr_band (O : OrrBlock K m s) (P : OrrBlock K n s)
    (hs : m+1 ∣ s) (ht : n+1 ∣ s)
    (u : (Fin r → ℕ) → Fin m → ℕ) (w : (Fin r → ℕ) → Fin n → ℕ)
    (t : (Fin r → ℕ) → ∀ v, H v)
    (he : ∀ j v, t j v = π v (make (torus v s (u j)) (torus v s (w j))
      (torus_det _ _ hs _) (torus_det _ _ ht _))) :
    ∃ B : BandData (∀ v, H v) t,
      B.P = orrLower h ∧ B.C = orrCompact h O P ∧ B.Ω = orrImage h (residualBox O) (residualBox P) := by
  obtain ⟨M,hM,hb⟩ := orr_conjugate_image h O P hs ht
  have e (i) : t i = fun v => π v (make (torus v s (u i)) (torus v s (w i))
      (torus_det _ _ hs _) (torus_det _ _ ht _)) := funext (he i)
  refine ⟨⟨orrLower _,orrCompact _ O P,orrImage _ (residualBox O) (residualBox P),M,
    orr_image_lower _ O P hs ht,orr_image_compact _ _ _ (residual_compact O) (residual_compact P)
      (fun x hx v => (residual_lower O hs x hx v).2) (fun y hy v => (residual_lower P ht y hy v).2),
    orr_compact _ O P,hM,fun i => ?_,fun i g hg hc => ?_,fun i g hg => ?_⟩,rfl,rfl,rfl⟩
  · rw [e]
    exact orr_torus_lower _ hs ht _ _
  · rw [e]
    exact orr_torus_commutes _ O P hs ht _ _ _ hg hc
  · rw [e]
    exact hb (u i) (w i) g hg

theorem orr_unipotent {J : Type} [LinearOrder J]
    (p : Projection K H (m+1) (n+1) k) (q : RootChart (m+1) (n+1) J)
    (he : ∀ v, p.proj v = π v) (x : J → CubicSiegel.RealCoords K) :
    unipotent p q x ∈ orrLower h := by
  intro v _
  change p.proj v _ ∈ _
  rw [he]
  exact ⟨_,pair_lower_unit _ _,rfl⟩

end SelmerRank.HigherSiegel
