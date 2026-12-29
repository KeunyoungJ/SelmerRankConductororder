import SelmerRank.CuspAssignments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Set

namespace SelmerRank

def CuspData.TorusCompatible (D : CuspData) (r scale : ℕ) : Prop :=
  (∀ i ∈ D.coords, (D.weights.getD i []).length = r) ∧
  (∀ j ∈ Finset.range D.roots.length, (D.roots.getD j []).length = r) ∧
  (∀ k ∈ Finset.range r, ∑ i ∈ D.coords, (D.weights.getD i []).getD k 0 = 0) ∧
  (∀ j ∈ Finset.range D.roots.length, ∀ k ∈ Finset.range r, 0 ≤ (D.roots.getD j []).getD k 0) ∧
  (∀ k ∈ Finset.range r, ∃ j ∈ D.simple, j ∈ Finset.range D.roots.length ∧
    ∀ l ∈ Finset.range r, (D.roots.getD j []).getD l 0 = if k=l then (scale:ℤ) else 0) ∧
  (∀ i ∈ D.coords, ∑ k ∈ Finset.range r, max (-(D.weights.getD i []).getD k 0) 0 ≤ 5*(scale:ℤ))

instance (D : CuspData) (r scale : ℕ) : Decidable (D.TorusCompatible r scale) := by
  unfold CuspData.TorusCompatible
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem cuspTorus3 : cuspData3.TorusCompatible 2 3 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem cuspTorus4 : cuspData4.TorusCompatible 4 4 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem cuspTorus5 : cuspData5.TorusCompatible 8 5 := by decide

/-- Evaluate the weight on logarithmic simple-root coordinates. -/
def logWeight (r scale : ℕ) (x : ℕ → ℝ) (w : List ℤ) : ℝ :=
  (∑ k ∈ Finset.range r, (w.getD k 0:ℝ)*x k)/scale

theorem logWeight_add {r scale : ℕ} (x : ℕ → ℝ) {a b : List ℤ}
    (ha : a.length = r) (hb : b.length = r) :
    logWeight r scale x (addWeight a b) = logWeight r scale x a+logWeight r scale x b := by
  unfold logWeight
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hka : k < a.length := by rw [ha]; exact Finset.mem_range.mp hk
  have hkb : k < b.length := by rw [hb]; exact Finset.mem_range.mp hk
  have hkc : k < (addWeight a b).length := by simp [addWeight,List.length_zipWith,ha,hb]; exact Finset.mem_range.mp hk
  rw [List.getD_eq_getElem _ _ hkc,List.getD_eq_getElem _ _ hka,List.getD_eq_getElem _ _ hkb]
  simp only [addWeight,List.getElem_zipWith,Int.cast_add]
  ring

theorem CuspData.logWeight_sum {D : CuspData} {r scale : ℕ} (hD : D.TorusCompatible r scale)
    (x : ℕ → ℝ) :
    ∑ i ∈ D.coords, logWeight r scale x (D.weights.getD i []) = 0 := by
  unfold logWeight
  rw [← Finset.sum_div,Finset.sum_comm]
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro k hk
  rw [← Finset.sum_mul,← Int.cast_sum,hD.2.2.1 k hk,Int.cast_zero,zero_mul]

theorem CuspData.logRoot_nonneg {D : CuspData} {r scale : ℕ} (hD : D.TorusCompatible r scale)
    (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k)
    (j : ℕ) (hj : j ∈ Finset.range D.roots.length) :
    0 ≤ logWeight r scale x (D.roots.getD j []) := by
  unfold logWeight
  exact div_nonneg (Finset.sum_nonneg fun k hk => mul_nonneg (by exact_mod_cast hD.2.2.2.1 j hj k hk) (hx k hk)) (by positivity)

theorem CuspData.logRoot_simple {D : CuspData} {r scale : ℕ} (hD : D.TorusCompatible r scale)
    (hs : 0 < scale) (x : ℕ → ℝ) (k : ℕ) (hk : k ∈ Finset.range r) :
    ∃ j ∈ D.simple, j ∈ Finset.range D.roots.length ∧ logWeight r scale x (D.roots.getD j []) = x k := by
  obtain ⟨j,hj,hj',he⟩ := hD.2.2.2.2.1 k hk
  refine ⟨j,hj,hj',?_⟩
  unfold logWeight
  rw [Finset.sum_congr rfl (fun l hl => by rw [he l hl])]
  rw [Finset.sum_eq_single k]
  · simp [show (scale:ℝ) ≠ 0 by positivity]
  · intro l hl hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn hk).elim


theorem CuspData.logWeight_lower {D : CuspData} {r scale : ℕ} (hD : D.TorusCompatible r scale)
    (hs : 0 < scale) (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k) (M : ℝ)
    (hM : 0 ≤ M) (hmax : ∀ k ∈ Finset.range r, x k ≤ M) (i : ℕ) (hi : i ∈ D.coords) :
    -5*M ≤ logWeight r scale x (D.weights.getD i []) := by
  have hs' : (0:ℝ) < scale := by exact_mod_cast hs
  unfold logWeight
  apply (le_div_iff₀ hs').mpr
  have hsum : ∑ k ∈ Finset.range r, (max (-(D.weights.getD i []).getD k 0) 0:ℤ) ≤ 5*(scale:ℤ) :=
    hD.2.2.2.2.2 i hi
  have hsum' : ∑ k ∈ Finset.range r, ((max (-(D.weights.getD i []).getD k 0) 0:ℤ):ℝ) ≤ 5*(scale:ℝ) := by exact_mod_cast hsum
  calc
    _ = -(5*(scale:ℝ))*M := by ring
    _ ≤ -(∑ k ∈ Finset.range r, ((max (-(D.weights.getD i []).getD k 0) 0:ℤ):ℝ))*M :=
      mul_le_mul_of_nonneg_right (neg_le_neg hsum') hM
    _ = ∑ k ∈ Finset.range r, -((max (-(D.weights.getD i []).getD k 0) 0:ℤ):ℝ)*M := by rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      let a := (D.weights.getD i []).getD k 0
      change -(↑(max (-a) 0):ℝ)*M ≤ (a:ℝ)*x k
      rw [Int.cast_max,Int.cast_neg,Int.cast_zero]
      by_cases ha : 0 ≤ (a:ℝ)
      · rw [max_eq_right (by linarith)]
        exact (by simpa using mul_nonneg ha (hx k hk))
      · rw [max_eq_left (by linarith),neg_neg]
        exact mul_le_mul_of_nonpos_left (hmax k hk) (by linarith)

/-- The logarithm of the torus-weighted product over the nonzero
coordinates is bounded using the injective positive-root assignment. -/
theorem cuspLogProduct_bound {D : CuspData} {r scale : ℕ} (hD : D.TorusCompatible r scale)
    (x : ℕ → ℝ) (hx : ∀ k ∈ Finset.range r, 0 ≤ x k)
    (U : Finset ℕ) (hU : U ⊆ D.coords) (j : ℕ) (hj : j ∈ Finset.range D.roots.length)
    (f : ℕ → ℕ) (hf : D.Assignment U j f) (t c : ℝ) (hc : c ≤ 0)
    (hn : ∀ i ∈ D.coords \ U, c ≤ t+logWeight r scale x (D.weights.getD i [])) :
    (∑ i ∈ D.coords \ U, (t+logWeight r scale x (D.weights.getD i []))) -
      (∑ l ∈ Finset.range D.roots.length, logWeight r scale x (D.roots.getD l [])) ≤
      (D.coords.card:ℝ)*t-(D.coords.card:ℝ)*c-logWeight r scale x (D.roots.getD j []) := by
  let w := fun i => logWeight r scale x (D.weights.getD i [])
  let b := fun l => logWeight r scale x (D.roots.getD l [])
  have he : ∀ i ∈ U, c ≤ t+w i+b (f i) := by
    intro i hi
    obtain ⟨hf₁,_,l,hl,he⟩ := hf.2 i hi
    have hsum := logWeight_add (scale:=scale) x (hD.1 i (hU hi)) (hD.2.1 (f i) (Finset.mem_range.mpr hf₁))
    rw [he] at hsum
    have hh := hn l hl
    change c ≤ t+w l at hh
    change w l = w i+b (f i) at hsum
    linarith
  have hsum := Finset.sum_le_sum (s:=U) he
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at hsum
  have hinj := Finset.card_image_iff.mp hf.1
  have himage : U.image f ⊆ (Finset.range D.roots.length).erase j := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_erase.mpr ⟨(hf.2 i hi).2.1,Finset.mem_range.mpr (hf.2 i hi).1⟩
  have hroot : ∑ i ∈ U, b (f i) ≤ (∑ l ∈ Finset.range D.roots.length, b l)-b j := by
    rw [← Finset.sum_image hinj]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg himage (fun l hl _ =>
      CuspData.logRoot_nonneg hD x hx l (Finset.mem_of_mem_erase hl))
    have he := Finset.sum_erase_add (Finset.range D.roots.length) b hj
    linarith
  have hw := Finset.sum_sdiff hU (f:=w)
  rw [CuspData.logWeight_sum hD x] at hw
  have hcard := Finset.card_sdiff_add_card_eq_card hU
  have hcard' : ((D.coords \ U).card:ℝ)+(U.card:ℝ)=D.coords.card := by exact_mod_cast hcard
  have hcn := mul_nonneg (show 0 ≤ ((D.coords \ U).card:ℝ) by positivity) (neg_nonneg.mpr hc)
  change (∑ i ∈ D.coords \ U, (t+w i))-(∑ l ∈ Finset.range D.roots.length,b l) ≤ _
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  change _ ≤ (D.coords.card:ℝ)*t-(D.coords.card:ℝ)*c-b j
  nlinarith only [hsum,hroot,hw,hcn, congrArg (fun z : ℝ => z*t) hcard',congrArg (fun z : ℝ => z*c) hcard']

/-- Forced zeros imply that the omitted simple-root factor yields a
saving of one tenth of the radial parameter, along with integrability
in every logarithmic coordinate. -/
theorem cuspLogSaving {r : ℕ} (hr : 0 < r) (x : ℕ → ℝ) (M t c : ℝ)
    (_hM : 0 ≤ M) (hx : ∀ k ∈ Finset.range r, x k ≤ M)
    (ht : t < 5*M+c) (hc : c ≤ 0) :
    -M ≤ -t/10-(∑ k ∈ Finset.range r, x k)/(2*(r:ℝ)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hh : ∑ k ∈ Finset.range r, x k ≤ (r:ℝ)*M := by
    calc
      _ ≤ ∑ _k ∈ Finset.range r, M := Finset.sum_le_sum hx
      _ = _ := by simp [nsmul_eq_mul]
  have he : (∑ k ∈ Finset.range r, x k)/(2*(r:ℝ)) ≤ M/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(r:ℝ))).mpr
    linarith
  linarith

theorem cuspIntegral_oneDimensional (a M : ℝ) (ha : 0 < a) (hM : 0 < M) :
    ∫ y in Ioi M, y^(-1-a) = M^(-a)/a := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -1-a < -1) hM,show -1-a+1 = -a by ring]
  ring

end SelmerRank
