import SelmerRank.HigherUnipotent
import SelmerRank.HigherSiegelTail

/-! The real unipotent coordinates of the two factors, modulo the
central subgroup. Separation only uses the normalized coefficient functions. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical Pointwise NumberField ENNReal
namespace SelmerRank.HigherSiegel
open CubicSiegel HigherUnipotent
variable {K : Type} [Field K] [NumberField K] {m n k r : ℕ} {J : Type} [LinearOrder J]

structure RootChart (m n : ℕ) (J : Type) [LinearOrder J] where
  first : Fin m → Fin m → J
  second : Fin n → Fin n → J
  orderedFirst : ∀ i j, j < i → ∀ l < i, ∀ a < l, first l a < first i j
  orderedSecond : ∀ i j, j < i → ∀ l < i, ∀ a < l, second l a < second i j
  cover : ∀ j, (∃ i a, a < i ∧ first i a = j) ∨ (∃ i a, a < i ∧ second i a = j)

variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]

structure Projection (K : Type) [Field K] [NumberField K] (G : InfinitePlace K → Type)
    [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] (m n k : ℕ) [NeZero m] [NeZero n] where
  proj : ∀ v, Ker v.Completion m n k →* G v
  cproj : ∀ v, Continuous (proj v)
  entry : ∀ v, G v → HigherWeilDiscrete.Index m n → v.Completion
  centry : ∀ v i, Continuous (fun g => entry v g i)
  recover : ∀ v (h : Ker v.Completion m n k), h.val.1.val 0 0 = 1 → h.val.2.val 0 0 = 1 →
    entry v (proj v h) =
    HigherWeilDiscrete.entries h.val.1 h.val.2

variable [NeZero m] [NeZero n] (p : Projection K G m n k) (q : RootChart m n J)

def unipotent (x : J → RealCoords K) (v : InfinitePlace K) : G v :=
  p.proj v (block (fun i j => x (q.first i j)) (fun i j => x (q.second i j)) v)

theorem unipotent_continuous : Continuous (unipotent p q) := by
  apply continuous_pi
  intro v
  have h : Continuous (fun t : J → RealCoords K => block (k:=k) (fun i j => t (q.first i j))
      (fun i j => t (q.second i j)) v) :=
    block_continuous (k:=k) (fun t : J → RealCoords K => fun i j => t (q.first i j))
      (fun t : J → RealCoords K => fun i j => t (q.second i j))
      (fun _ _ => continuous_apply _) (fun _ _ => continuous_apply _) v
  exact (p.cproj v).comp h

def coordinate (g : ∀ v, G v) (i : HigherWeilDiscrete.Index m n) : RealCoords K :=
  coords K (InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => p.entry v (g v) i))

theorem coordinate_continuous (i : HigherWeilDiscrete.Index m n) : Continuous (fun g => coordinate p g i) :=
  (coords K).continuous.comp (HigherWeilDiscrete.pack_continuous
    (fun v (g : ∀ w, G w) => p.entry v (g v) i) (fun v => (p.centry v i).comp (continuous_apply v)))

theorem separation (L : Set (∀ v, G v)) (hL : IsCompact L) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y, (unipotent p q x)⁻¹ * unipotent p q y ∈ L →
      ∀ j, (∀ l < j, x l = y l) → ∀ t, |x j t - y j t| ≤ R := by
  let f := fun g => fun i => coordinate p g i
  have hf : Continuous f := continuous_pi (coordinate_continuous p)
  obtain ⟨R,hR⟩ := (hL.image hf).isBounded.exists_norm_le
  refine ⟨max R 0,le_max_right _ _,fun x y h j hj t => ?_⟩
  let w := (unipotent p q x)⁻¹ * unipotent p q y
  have hb (a : HigherWeilDiscrete.Index m n)
      (he : ∀ v, p.entry v (w v) a = lift v (y j - x j)) : |x j t - y j t| ≤ max R 0 := by
    have h₁ := hR _ (mem_image_of_mem f h)
    have h₂ := (norm_le_pi_norm (f w) a).trans h₁
    have h₃ := (norm_le_pi_norm (coordinate p w a) t).trans h₂
    unfold coordinate at h₃
    simp_rw [he] at h₃
    rw [lift_pack,Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm] at h₃
    exact h₃.trans (le_max_left _ _)
  rcases q.cover j with ⟨i,a,ha,rfl⟩|⟨i,a,ha,rfl⟩
  · apply hb (.inl (i,a))
    intro v
    change p.entry v ((p.proj v (block (k:=k) (fun i j => x (q.first i j)) (fun i j => x (q.second i j)) v))⁻¹ *
      p.proj v (block (k:=k) (fun i j => y (q.first i j)) (fun i j => y (q.second i j)) v)) _ = _
    rw [←map_inv,←map_mul,p.recover _ _ (relative_head _ _) (relative_head _ _),lift_sub]
    apply first_entry _ _ _ _ _ _ _ ha
    intro l hl k hk
    simp only [hj _ (q.orderedFirst _ _ ha l hl k hk)]
  · apply hb (.inr (i,a))
    intro v
    change p.entry v ((p.proj v (block (k:=k) (fun i j => x (q.first i j)) (fun i j => x (q.second i j)) v))⁻¹ *
      p.proj v (block (k:=k) (fun i j => y (q.first i j)) (fun i j => y (q.second i j)) v)) _ = _
    rw [←map_inv,←map_mul,p.recover _ _ (relative_head _ _) (relative_head _ _),lift_sub]
    apply second_entry _ _ _ _ _ _ _ ha
    intro l hl k hk
    simp only [hj _ (q.orderedSecond _ _ ha l hl k hk)]

variable {a b : ℕ} (s : ℕ) (h₁ : a+1 ∣ s) (h₂ : b+1 ∣ s)
    (P : Projection K G (a+1) (b+1) k) (Q : RootChart (a+1) (b+1) J)

def split (X : Fin a → ℕ) (Y : Fin b → ℕ) (v : InfinitePlace K) : G v :=
  P.proj v (make (torus v s X) (torus v s Y) (torus_det v _ h₁ _) (torus_det v _ h₂ _))

theorem contract (X : Fin a → ℕ) (Y : Fin b → ℕ) (w : J → ℕ)
    (hx : ∀ i j, j < i → w (Q.first i j) = s * (exponent X i - exponent X j))
    (hy : ∀ i j, j < i → w (Q.second i j) = s * (exponent Y i - exponent Y j))
    (x : J → RealCoords K) :
    (split s h₁ h₂ P X Y)⁻¹ * unipotent P Q x * split s h₁ h₂ P X Y =
      unipotent P Q (fun j => (4:ℝ)⁻¹^(w j) • x j) := by
  funext v
  simp only [Pi.mul_apply,Pi.inv_apply,split,unipotent,←map_inv,←map_mul]
  apply congrArg (P.proj v)
  apply Subtype.ext
  apply Prod.ext
  · change (torus v s X)⁻¹ * unit (fun i j => lift v (x (Q.first i j))) * torus v s X = _
    rw [torus_contract v s X (fun i j => x (Q.first i j))]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change lower _ i j = lower (fun i j => lift v ((4:ℝ)⁻¹^(w (Q.first i j)) • x (Q.first i j))) i j
    by_cases e : j < i
    · simp [lower,e,hx i j e]
    · simp [lower,e]
  · change (torus v s Y)⁻¹ * unit (fun i j => lift v (x (Q.second i j))) * torus v s Y = _
    rw [torus_contract v s Y (fun i j => x (Q.second i j))]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change lower _ i j = lower (fun i j => lift v ((4:ℝ)⁻¹^(w (Q.second i j)) • x (Q.second i j))) i j
    by_cases e : j < i
    · simp [lower,e,hy i j e]
    · simp [lower,e]

def spacing (K : Type) [Field K] [NumberField K] (s : ℕ) :=
  (Module.finrank ℚ K : ℝ) * s * Real.log 4

theorem spacing_pos (hs : 0 < s) : 0 < spacing K s := by
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  exact mul_pos (mul_pos hn (by exact_mod_cast hs)) (Real.log_pos (by norm_num))

theorem root_log {D : CuspData} (hs : 0 < s) (u : Fin r → ℕ) :
    rootLog D s (radii (spacing K s) u) =
      (Module.finrank ℚ K:ℝ) * (∑ j ∈ Finset.range D.roots.length,
        ∑ i : Fin r, ((D.roots.getD j []).getD i.val 0:ℝ) * u i) * Real.log 4 := by
  unfold rootLog
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold logWeight
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [cuspLogCoordinates,Fin.isLt,dite_true,Fin.eta,radii,Real.log_exp,spacing]
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hs₁ : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

variable [Fintype J] [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
    [MeasurableSpace (∀ v, G v)] [BorelSpace (∀ v, G v)]
    (μ : Measure (∀ v, G v)) [μ.IsHaarMeasure]

theorem arch_bands (D : CuspData) (hs : 0 < s) (X : (Fin r → ℕ) → Fin a → ℕ)
    (Y : (Fin r → ℕ) → Fin b → ℕ) (w : (Fin r → ℕ) → J → ℕ)
    (hx : ∀ u i j, j < i → w u (Q.first i j) = s * (exponent (X u) i - exponent (X u) j))
    (hy : ∀ u i j, j < i → w u (Q.second i j) = s * (exponent (Y u) i - exponent (Y u) j))
    (hroot : ∀ u, (∑ j, w u j : ℕ) = ∑ j ∈ Finset.range D.roots.length,
      ∑ i : Fin r, ((D.roots.getD j []).getD i.val 0).toNat * u i)
    (hpos : ∀ j ∈ Finset.range D.roots.length, ∀ i : Fin r, 0 ≤ (D.roots.getD j []).getD i.val 0)
    (B C : Subgroup (∀ v, G v)) (Ω M : Set (∀ v, G v))
    (hΩ : Ω ⊆ B) (hc : IsCompact Ω) (hC : IsCompact (C : Set (∀ v, G v))) (hM : IsCompact M)
    (ha : ∀ u, split s h₁ h₂ P (X u) (Y u) ∈ B)
    (hcomm : ∀ u g, g ∈ B → g ∈ C → Commute (split s h₁ h₂ P (X u) (Y u)) g)
    (hd : ∀ u g, g ∈ Ω → (split s h₁ h₂ P (X u) (Y u))⁻¹ * g * split s h₁ h₂ P (X u) (Y u) ∈ M)
    (hu : ∀ x, unipotent P Q x ∈ B) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ u, μ (siegelBand Ω (split s h₁ h₂ P (X u) (Y u)) C) ≤
      ENNReal.ofReal (V * Real.exp (-rootLog D s (radii (spacing K s) u))) := by
  obtain ⟨R,hR,hsep⟩ := separation P Q _ ((hc.mul hC).mul hc.inv)
  obtain ⟨V,hV,he⟩ := bands μ B C Ω M hΩ hc hC hM _ w ha hcomm hd _
    (unipotent_continuous P Q) hu R hR hsep
    (fun u => contract s h₁ h₂ P Q _ _ _ (hx u) (hy u))
  refine ⟨V,hV,fun u => (he u).trans_eq ?_⟩
  have hd' : ((∑ j, w u j : ℕ):ℝ) = ∑ j ∈ Finset.range D.roots.length,
      ∑ i : Fin r, ((D.roots.getD j []).getD i.val 0:ℝ) * u i := by
    rw [hroot,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg (hpos j hj i)
  rw [root_log s hs,Nat.cast_mul,hd',neg_mul]

end SelmerRank.HigherSiegel
