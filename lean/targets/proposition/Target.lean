import Mathlib

noncomputable def hypercubeWalkKrawtchouk (d h j : ℕ) : ℝ :=
  (Finset.range (h + 1)).sum fun q =>
    (-1 : ℝ) ^ q * (Nat.choose j q : ℝ) * (Nat.choose (d - j) (h - q) : ℝ)

noncomputable def hypercubeWalkRho (d : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Finset.range (d + 1)).sum fun h =>
    w h * hypercubeWalkKrawtchouk d h j / (Nat.choose d h : ℝ)

noncomputable def hypercubeWalkPairAverage (d k : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ *
    ((Finset.range (d - k + 1)).sum fun i =>
      (Finset.range (k + 1)).sum fun j =>
        (Nat.choose (d - k) i : ℝ) * (Nat.choose k j : ℝ) * g (i + j) (i + k - j))

noncomputable def hypercubeWalkContinuousKernel (ρ : ℕ → ℝ) (u v : ℕ) : ℝ := by
  classical
  exact if ρ u = ρ v then 1 else 0

noncomputable def hypercubeWalkDiscreteKernel (ρ : ℕ → ℝ) (k u v : ℕ) : ℝ := by
  classical
  exact if ρ u = ρ v then
    if |ρ u| < 1 then (1 + (ρ k - ρ u * ρ v) / (1 - ρ u ^ 2)) / 2 else 1
  else 0

noncomputable def hypercubeWalkDelta (d : ℕ) (ρ : ℕ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact hypercubeWalkPairAverage d k fun u v =>
    if ρ u = ρ v ∧ |ρ u| < 1 then (1 - ρ k) / (2 * (1 - ρ u ^ 2)) else 0

noncomputable def hypercubeWalkRadius (d h : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨min ((h : ℝ) / (d : ℝ)) 1,
    ⟨le_min (div_nonneg (by positivity) (by positivity)) zero_le_one,
      min_le_right _ _⟩⟩

noncomputable def hypercubeWalkRadialIntegral (d : ℕ) (coeff : ℕ → ℝ)
    (f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ *
    ((Finset.range (d + 1)).sum fun h =>
      (Nat.choose d h : ℝ) * f (hypercubeWalkRadius d h) *
        ((Finset.range (d + 1)).sum fun k => coeff k * hypercubeWalkKrawtchouk d k h))

def hypercubeWalkRadialConverges (coeff : ℕ → ℕ → ℝ)
    (π : MeasureTheory.ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Prop :=
  ∀ f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ,
    Filter.Tendsto (fun d => hypercubeWalkRadialIntegral d (coeff d) f) Filter.atTop
      (nhds (MeasureTheory.integral
        (π : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) (fun x => f x)))

def wishpool_target_prop : Prop :=
  ∀ (w : ℕ → ℕ → ℝ)
    (_hw : ∀ d h, h ≤ d → 0 ≤ w d h)
    (_ht : ∀ d, (Finset.range (d + 1)).sum (w d) = 1)
    (π : MeasureTheory.ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
    let continuousLimit := hypercubeWalkRadialConverges
      (fun d k => hypercubeWalkPairAverage d k
        (hypercubeWalkContinuousKernel (hypercubeWalkRho d (w d)))) π
    let discreteLimit := hypercubeWalkRadialConverges
      (fun d k => hypercubeWalkPairAverage d k
        (hypercubeWalkDiscreteKernel (hypercubeWalkRho d (w d)) k)) π
    (continuousLimit ∨ discreteLimit) →
      ((continuousLimit ∧ discreteLimit) ↔
        ∀ k : ℕ, 0 < k →
          Filter.Tendsto (fun d => hypercubeWalkDelta d (hypercubeWalkRho d (w d)) k)
            Filter.atTop (nhds 0))
