import Mathlib

def wishpool_target_prop : Prop :=
  let Signs := Bool × Bool × Bool × Bool
  let Vertex := (Fin 4 × Bool) ⊕ Signs
  let Event := Bool ⊕ Vertex
  let sign : Bool → ℝ := fun b => if b then 1 else -1
  let vector : Vertex → Fin 4 → ℝ := fun
    | .inl (i, b), j => if i = j then sign b else 0
    | .inr s, j => ![sign s.1 / 2, sign s.2.1 / 2, sign s.2.2.1 / 2, sign s.2.2.2 / 2] j
  let antipode : Vertex → Vertex := fun
    | .inl (i, b) => .inl (i, !b)
    | .inr s => .inr (!s.1, !s.2.1, !s.2.2.1, !s.2.2.2)
  let probability : Event → Vertex → ℝ := fun
    | .inl b, _ => if b then 1 else 0
    | .inr v, x =>
      (1 + Finset.univ.sum (fun i : Fin 4 => vector v i * vector x i)) / 2
  let normalized : (Event → ℝ) → Prop := fun weights =>
    (∀ e, 0 ≤ weights e) ∧ Finset.univ.sum weights = 1
  let evaluate : (Event → ℝ) → Vertex → ℝ := fun weights x =>
    Finset.univ.sum (fun e : Event => weights e * probability e x)
  ∃ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∃ (μ : Vertex → MeasureTheory.Measure Ω) (response : Vertex → Ω → ℝ),
      let respond : Event → Ω → ℝ := fun
        | .inl b, _ => if b then 1 else 0
        | .inr v, ω => response v ω
      (∀ x, MeasureTheory.IsProbabilityMeasure (μ x)) ∧
      (∀ v, Measurable (response v)) ∧
      (∀ v ω, 0 ≤ response v ω ∧ response v ω ≤ 1) ∧
      (∀ v ω, response v ω + response (antipode v) ω = 1) ∧
      (∀ x v,
        MeasureTheory.integral (μ x) (response v) = probability (.inr v) x) ∧
      (∀ a b : Event → ℝ, normalized a → normalized b →
        (∀ x : Vertex, evaluate a x = evaluate b x) →
        ∀ ω : Ω,
          Finset.univ.sum (fun e : Event => a e * respond e ω) =
          Finset.univ.sum (fun e : Event => b e * respond e ω))
