import SelmerRank.HigherHilbertCoordinates

/-! Independence of the local character at a prime of the choice of other
ramified primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open CubicDivisor CubicIdealSeries
variable {K : Type} [Field K] [NumberField K]
variable (a b c : Kˣ) (ha : ∀ x : K, x^2 ≠ a.val) (hb : ∀ x : K, x^2 ≠ b.val)
  (hc : ∀ x : K, x^2 ≠ c.val) [NumberField (QuadraticField a ha)] [NumberField (QuadraticField b hb)]
  [NumberField (QuadraticField c hc)]
  (σ₁ : QuadraticField a ha ≃ₐ[K] QuadraticField a ha) (h₁ : σ₁ ≠ 1)
  (σ₂ : QuadraticField b hb ≃ₐ[K] QuadraticField b hb) (h₂ : σ₂ ≠ 1)
  (σ₃ : QuadraticField c hc ≃ₐ[K] QuadraticField c hc) (h₃ : σ₃ ≠ 1)

include h₁ h₂ h₃ in
theorem squareclass_triple (he : squareClass c = squareClass a * squareClass b) (S : Finset (FinitePrime K))
    (hu₁ : ∀ w : FinitePrime (QuadraticField a ha), underPrime K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hu₂ : ∀ w : FinitePrime (QuadraticField b hb), underPrime K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hu₃ : ∀ w : FinitePrime (QuadraticField c hc), underPrime K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    QuadraticEuler.SplitTriple (QuadraticField a ha) (QuadraticField b hb) (QuadraticField c hc) S := by
  obtain ⟨z,hz⟩ := (square_class_one (c / (a*b))).mp (by rw [map_div,he,map_mul,div_self'])
  have hc' : c = a*b*z^2 := by rw [hz,mul_comm,div_mul_cancel]
  intro v hv
  dsimp only
  rw [unramified_split_card a ha σ₁ h₁ v (fun w hw => hu₁ w (hw.symm ▸ hv)),
      unramified_split_card b hb σ₂ h₂ v (fun w hw => hu₂ w (hw.symm ▸ hv)),
      unramified_split_card c hc σ₃ h₃ v (fun w hw => hu₃ w (hw.symm ▸ hv)),
      show finiteHilbertBit v c (globalUniformizer v) = finiteHilbertBit v (a*b) (globalUniformizer v) by
        rw [hc',finiteHilbertBit,map_mul,map_pow,normBit_square_mul]; rfl,
      hilbert_finite_symm v (a*b),hilbert_finite_mul,
      hilbert_finite_symm v (globalUniformizer v) a,hilbert_finite_symm v (globalUniformizer v) b]
  generalize finiteHilbertBit v a (globalUniformizer v) = u
  generalize finiteHilbertBit v b (globalUniformizer v) = t
  revert u t
  decide

local notation "G" => Multiplicative (ZMod 2)
variable {f₁ f₂ f₃ : FinitePrime K → Kˣ →* G} {b₁ b₂ b₃ : InfinitePlace K → Kˣ →* G}

theorem quadratic_squareclass_product (hBW : BarroeroWidmerInput) (he : squareClass c = squareClass a * squareClass b)
    (h₁ : QuadraticCharacters a ha f₁ b₁) (h₂ : QuadraticCharacters b hb f₂ b₂)
    (h₃ : QuadraticCharacters c hc f₃ b₃) (v : FinitePrime K) (x : Kˣ) :
    f₁ v x * f₂ v x * f₃ v x = 1 ∧ ∀ w, b₁ w x * b₂ w x * b₃ w x = 1 := by
  let S := insert v ((ramified K (QuadraticField a ha)).image (underPrime K) ∪
    (ramified K (QuadraticField b hb)).image (underPrime K) ∪
    (ramified K (QuadraticField c hc)).image (underPrime K))
  let m := fun u : S => 3*localNatOrder u.val (2:LocalIntegers u.val)+1
  obtain ⟨g₁,hg₁⟩ := h₁.comparisons S m (fun _ => le_rfl) (fun w => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩))))
  obtain ⟨g₂,hg₂⟩ := h₂.comparisons S m (fun _ => le_rfl) (fun w => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩))))
  obtain ⟨g₃,hg₃⟩ := h₃.comparisons S m (fun _ => le_rfl) (fun w => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩)))
  obtain ⟨σ₁,n₁⟩ := hilbert_nontrivial_aut a ha
  obtain ⟨σ₂,n₂⟩ := hilbert_nontrivial_aut b hb
  obtain ⟨σ₃,n₃⟩ := hilbert_nontrivial_aut c hc
  have ht := squareclass_triple a b c ha hb hc σ₁ n₁ σ₂ n₂ σ₃ n₃ he S
    hg₁.label.unramified hg₂.label.unramified hg₃.label.unramified
  exact ⟨ray_comparison_finite S m (fun _ => le_rfl) hg₁ hg₂ hg₃ ht hBW
    ⟨v,Finset.mem_insert_self _ _⟩ x,fun w =>
    ray_comparison_arch S m (fun _ => le_rfl) hg₁ hg₂ hg₃ ht hBW w x⟩

end SelmerRank.HigherRecord

