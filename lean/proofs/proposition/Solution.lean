-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.Quantum.Dynamics.SymmetricHypercubeWalk.Criterion

open Filter Finset MeasureTheory HypercubeWalsh
open scoped BigOperators Topology

set_option autoImplicit false

/-! Compare the frozen shell formulas with the coefficients of the pinned walks. -/

private theorem publication_krawtchouk (d h k : ℕ) :
    hypercubeWalkKrawtchouk d h k = krawtchouk d k h := by
  classical
  let term : ℕ → ℝ := fun j =>
    if j ≤ h then (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((d - k).choose (h - j) : ℝ)
    else 0
  have range_le {a b : ℕ} (hab : a ≤ b) : range (a + 1) ⊆ range (b + 1) :=
    fun _ hj => mem_range.mpr ((mem_range.mp hj).trans_le (Nat.succ_le_succ hab))
  calc
    _ = ∑ j ∈ range (h + 1), term j := by
      unfold hypercubeWalkKrawtchouk
      apply sum_congr rfl
      intro j hj
      simp [term, Nat.le_of_lt_succ (mem_range.mp hj)]
    _ = ∑ j ∈ range (max h k + 1), term j := by
      apply sum_subset (range_le (le_max_left h k))
      intro j _ hj
      have hj' : ¬ j ≤ h := by simpa [Nat.lt_succ_iff] using hj
      simp [term, hj']
    _ = ∑ j ∈ range (k + 1), term j := by
      symm
      apply sum_subset (range_le (le_max_right h k))
      intro j _ hj
      have hj' : k < j := by simpa [Nat.lt_succ_iff, not_le] using hj
      simp [term, Nat.choose_eq_zero_of_lt hj']
    _ = _ := rfl

private theorem publication_rho (d : ℕ) (w : ℕ → ℝ) :
    hypercubeWalkRho d w = rho d w := by
  funext k
  unfold hypercubeWalkRho rho
  apply sum_congr rfl
  intro h _
  simp only [publication_krawtchouk, div_eq_mul_inv]
  ring

private theorem publication_delta (d : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    hypercubeWalkDelta d (hypercubeWalkRho d w) k = delta d (rho d w) k := by
  classical
  rw [publication_rho]
  unfold hypercubeWalkDelta delta hypercubeWalkPairAverage shellPairSum
  apply congrArg (fun a : ℝ => ((2 : ℝ) ^ d)⁻¹ * a)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold shellGap
  by_cases h : rho d w (i + j) = rho d w (i + k - j) ∧ |rho d w (i + j)| < 1
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem publication_continuous_coefficient (d : ℕ) (ρ : ℕ → ℝ) (k : ℕ) :
    hypercubeWalkPairAverage d k (hypercubeWalkContinuousKernel ρ) = collisions d ρ k := by
  classical
  unfold hypercubeWalkPairAverage collisions shellPairSum
  apply congrArg (fun a : ℝ => ((2 : ℝ) ^ d)⁻¹ * a)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold hypercubeWalkContinuousKernel
  by_cases h : ρ (i + j) = ρ (i + k - j)
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem publication_discrete_coefficient (d : ℕ) (ρ : ℕ → ℝ) (k : ℕ) :
    hypercubeWalkPairAverage d k (hypercubeWalkDiscreteKernel ρ k) =
      collisions d ρ k - delta d ρ k := by
  classical
  have hkernel (u v : ℕ) :
      hypercubeWalkDiscreteKernel ρ k u v =
        hypercubeWalkContinuousKernel ρ u v - shellGap ρ k u v := by
    unfold hypercubeWalkDiscreteKernel hypercubeWalkContinuousKernel shellGap
    by_cases huv : ρ u = ρ v
    · by_cases hu : |ρ u| < 1
      · simp only [if_pos huv, if_pos hu, if_pos (And.intro huv hu)]
        have hp := abs_lt.mp hu
        have hprod : 0 < (1 - ρ u) * (1 + ρ u) :=
          mul_pos (by linarith [hp.2]) (by linarith [hp.1])
        have hn : 0 < 1 - ρ u ^ 2 := by nlinarith only [hprod]
        rw [← huv]
        field_simp [ne_of_gt hn] <;> ring
      · simp only [if_pos huv, if_neg hu,
          if_neg (fun h : ρ u = ρ v ∧ |ρ u| < 1 => hu h.2), sub_zero]
    · simp only [if_neg huv,
        if_neg (fun h : ρ u = ρ v ∧ |ρ u| < 1 => huv h.1), sub_zero]
  unfold hypercubeWalkPairAverage collisions delta shellPairSum
  rw [← mul_sub, ← sum_sub_distrib]
  apply congrArg (fun a : ℝ => ((2 : ℝ) ^ d)⁻¹ * a)
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have hC :
      hypercubeWalkContinuousKernel ρ (i + j) (i + k - j) =
        (if ρ (i + j) = ρ (i + k - j) then 1 else 0) := by
    unfold hypercubeWalkContinuousKernel
    by_cases h : ρ (i + j) = ρ (i + k - j)
    · simp only [if_pos h]
    · simp only [if_neg h]
  rw [hkernel, hC, mul_sub]

private theorem publication_weight_le {d : ℕ} (x : Cube d) : weight x ≤ d := by
  simpa [weight] using card_le_card (subset_univ (support x))

/-- A kernel supported on one shell gives its character sum via the eigenvalue formula. -/
private theorem publication_shell_character {d : ℕ} (x : Cube d) (k : ℕ) (hk : k ≤ d) :
    (∑ a : Cube d, if weight a = k then character x a else 0) =
      krawtchouk d (weight x) k := by
  classical
  let w : ℕ → ℝ := fun h => if h = k then 1 else 0
  have hm : k ∈ range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
  have hw (h : ℕ) (_hh : h ≤ d) : 0 ≤ w h := by dsimp [w]; split <;> norm_num
  have ht : ∑ h ∈ range (d + 1), w h = 1 := by
    simp only [w, sum_ite_eq', if_pos hm]
  let K := shellKernel d w hw ht
  have he := (eigen_eq K x).symm.trans (eigen_eq_krawtchouk w hw ht x)
  change (∑ a : Cube d, (if weight a = k then 1 else 0) /
      (d.choose (weight a) : ℝ) * character x a) =
    ∑ h ∈ range (d + 1), (if h = k then 1 else 0) /
      (d.choose h : ℝ) * krawtchouk d (weight x) h at he
  have hs :
      (∑ h ∈ range (d + 1), (if h = k then (1 : ℝ) else 0) /
        (d.choose h : ℝ) * krawtchouk d (weight x) h) =
      (1 / (d.choose k : ℝ)) * krawtchouk d (weight x) k := by
    calc
      _ = ∑ h ∈ range (d + 1), if h = k then
          1 / (d.choose h : ℝ) * krawtchouk d (weight x) h else 0 := by
        apply sum_congr rfl
        intro h _
        by_cases hh : h = k <;> simp [hh]
      _ = _ := by rw [sum_ite_eq', if_pos hm]
  have hl :
      (∑ a : Cube d, (if weight a = k then (1 : ℝ) else 0) /
        (d.choose (weight a) : ℝ) * character x a) =
      (1 / (d.choose k : ℝ)) *
        (∑ a : Cube d, if weight a = k then character x a else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases ha : weight a = k <;> simp [ha]
  rw [hl, hs] at he
  have hchoose : (d.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  exact mul_left_cancel₀ (one_div_ne_zero hchoose) he

private theorem publication_sum_by_weight {d : ℕ} (f : ℕ → ℝ) :
    (∑ x : Cube d, f (weight x)) = ∑ h ∈ range (d + 1), (d.choose h : ℝ) * f h := by
  classical
  have hcard (h : ℕ) (hh : h ∈ range (d + 1)) :
      (∑ x : Cube d, if weight x = h then (1 : ℝ) else 0) = d.choose h := by
    have hc := publication_shell_character (origin : Cube d) h (Nat.le_of_lt_succ (mem_range.mp hh))
    have horigin : weight (origin : Cube d) = 0 := by simp [weight, support, origin]
    rw [horigin] at hc
    simpa [character, origin, sign, krawtchouk, range_one] using hc
  have hweight (x : Cube d) (_hx : x ∈ (univ : Finset (Cube d))) :
      weight x ∈ range (d + 1) := mem_range.mpr (Nat.lt_succ_of_le (publication_weight_le x))
  rw [← sum_fiberwise_of_maps_to (g := weight) hweight]
  apply sum_congr rfl
  intro h hh
  calc
    _ = ∑ x ∈ univ.filter (fun x : Cube d => weight x = h), f h := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = (∑ x ∈ univ.filter (fun x : Cube d => weight x = h), (1 : ℝ)) * f h := by
      rw [sum_mul]
      simp only [one_mul]
    _ = _ := by rw [sum_filter, hcard h hh]

private theorem publication_weighted_character {d : ℕ} (x : Cube d) (coeff : ℕ → ℝ) :
    (∑ c : Cube d, character c x * coeff (weight c)) =
      ∑ k ∈ range (d + 1), coeff k * hypercubeWalkKrawtchouk d k (weight x) := by
  classical
  have hweight (c : Cube d) : weight c ∈ range (d + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (publication_weight_le c))
  calc
    _ = ∑ c : Cube d, ∑ k ∈ range (d + 1),
        if weight c = k then character x c * coeff k else 0 := by
      apply sum_congr rfl
      intro c _
      rw [sum_ite_eq, if_pos (hweight c), character_comm c x]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [publication_krawtchouk, ← publication_shell_character x k
        (Nat.le_of_lt_succ (mem_range.mp hk)), mul_sum]
      apply sum_congr rfl
      intro c _
      by_cases h : weight c = k <;> simp [h, mul_comm]

private theorem publication_walsh_inversion {d : ℕ} (p : Cube d → ℝ) (x : Cube d) :
    ((2 : ℝ) ^ d)⁻¹ * (∑ c : Cube d, character c x * walshCoefficient p c) = p x := by
  classical
  have hterm (c y : Cube d) :
      ((2 : ℝ) ^ d)⁻¹ * (character c x * (character c y * p y)) =
        (basis x c * basis y c) * p y := by
    rw [character_comm c x, character_comm c y, ← scale_sq]
    unfold basis
    ring
  simp only [walshCoefficient, mul_sum, hterm]
  rw [sum_comm]
  simp only [← sum_mul, basis_orthonormal, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, if_true]

/-- Walsh inversion identifies the frozen shell sum with the pushforward integral. -/
private theorem publication_radial_integral {d : ℕ} (p : Cube d → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (coeff : ℕ → ℝ)
    (hc : ∀ c, walshCoefficient p c = coeff (weight c))
    (f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) :
    hypercubeWalkRadialIntegral d coeff f =
      ∫ x, f x ∂↑(HypercubeExchangeable.radialLaw (probabilityOfMass p hp ht)) := by
  classical
  have hr (x : Cube d) :
      HypercubeExchangeable.normalizedWeight x = hypercubeWalkRadius d (weight x) := by
    apply Subtype.ext
    change (weight x : ℝ) / d = min ((weight x : ℝ) / d) 1
    have hx : (weight x : ℝ) / d ≤ 1 :=
      (HypercubeExchangeable.normalizedWeight x).property.2
    exact (min_eq_left hx).symm
  have hmass (x : Cube d) :
      p x = ((2 : ℝ) ^ d)⁻¹ *
        (∑ k ∈ range (d + 1), coeff k * hypercubeWalkKrawtchouk d k (weight x)) := by
    rw [← publication_weighted_character x coeff]
    simpa only [hc] using (publication_walsh_inversion p x).symm
  have hnormalizedWeight :
      AEMeasurable (HypercubeExchangeable.normalizedWeight : Cube d → _)
        (probabilityOfMass p hp ht).toMeasure :=
    (measurable_of_finite _).aemeasurable
  change hypercubeWalkRadialIntegral d coeff f =
    ∫ x, f x ∂((probabilityOfMass p hp ht).map hnormalizedWeight).toMeasure
  have hf : StronglyMeasurable (fun x : Set.Icc (0 : ℝ) 1 => f x) :=
    f.continuous.stronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map, integral_map hnormalizedWeight hf.aestronglyMeasurable]
  change hypercubeWalkRadialIntegral d coeff f =
    ∫ x, f (HypercubeExchangeable.normalizedWeight x) ∂(pmfOfMass p hp ht).toMeasure
  rw [PMF.integral_eq_sum]
  simp only [pmfOfMass, PMF.ofFintype_apply, ENNReal.toReal_ofReal, hp, smul_eq_mul, hr]
  let F : ℕ → ℝ := fun h => f (hypercubeWalkRadius d h) *
    (∑ k ∈ range (d + 1), coeff k * hypercubeWalkKrawtchouk d k h)
  calc
    _ = ((2 : ℝ) ^ d)⁻¹ * (∑ h ∈ range (d + 1), (d.choose h : ℝ) * F h) := by
      simp only [hypercubeWalkRadialIntegral, F, mul_assoc]
    _ = ((2 : ℝ) ^ d)⁻¹ * (∑ x : Cube d, F (weight x)) := by
      rw [publication_sum_by_weight F]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [hmass x]
      dsimp [F]
      ring

private theorem publication_weak_convergence (p : (d : ℕ) → Cube d → ℝ)
    (hp : ∀ d x, 0 ≤ p d x) (ht : ∀ d, ∑ x, p d x = 1)
    (coeff : ℕ → ℕ → ℝ)
    (hc : ∀ d c, walshCoefficient (p d) c = coeff d (weight c))
    (π : ProbabilityMeasure HypercubeWeakLimit.UnitInterval) :
    hypercubeWalkRadialConverges coeff π ↔
      Tendsto (fun d => HypercubeExchangeable.radialLaw (probabilityOfMass (p d) (hp d) (ht d)))
        atTop (𝓝 π) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  have hIntegral (d : ℕ) := publication_radial_integral (p d) (hp d) (ht d) (coeff d) (hc d)
  simp only [hypercubeWalkRadialConverges, hIntegral]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro w hw ht π
  dsimp only
  let K (d : ℕ) := shellKernel d (w d) (hw d) (ht d)
  have hC := publication_weak_convergence (fun d => continuousAverage (K d))
    (fun d => continuousAverage_nonneg (K d)) (fun d => continuousAverage_total (K d))
    (fun d k => hypercubeWalkPairAverage d k
      (hypercubeWalkContinuousKernel (hypercubeWalkRho d (w d))))
    (by
      intro d c
      rw [publication_rho, publication_continuous_coefficient]
      exact finite_shell_collisions (w d) (hw d) (ht d) c) π
  have hD := publication_weak_convergence (fun d => discreteAverage (K d))
    (fun d => discreteAverage_nonneg (K d)) (fun d => discreteAverage_total (K d))
    (fun d k => hypercubeWalkPairAverage d k
      (hypercubeWalkDiscreteKernel (hypercubeWalkRho d (w d)) k))
    (by
      intro d c
      rw [publication_rho, publication_discrete_coefficient]
      have h := finite_shell_gap (w d) (hw d) (ht d) c
      rw [finite_shell_collisions (w d) (hw d) (ht d) c] at h
      change walshCoefficient (discreteAverage (shellKernel d (w d) (hw d) (ht d))) c = _
      linarith only [h]) π
  change hypercubeWalkRadialConverges _ π ↔
    Tendsto (fun d => HypercubeExchangeable.radialLaw (continuousShellLaw w hw ht d))
      atTop (𝓝 π) at hC
  change hypercubeWalkRadialConverges _ π ↔
    Tendsto (fun d => HypercubeExchangeable.radialLaw (discreteShellLaw w hw ht d))
      atTop (𝓝 π) at hD
  rw [hC, hD]
  simp only [publication_delta]
  exact HypercubeWalsh.common_shell_weakLimit_iff_gap w hw ht π
