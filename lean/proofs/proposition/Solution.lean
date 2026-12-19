import Mathlib
import Target

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro Signs Vertex Event sign vector antipode probability normalized evaluate
  have hsign_sq : ∀ b : Bool, (sign b) ^ 2 = 1 := by
    intro b; cases b <;> norm_num [sign]
  have hsign_not : ∀ b : Bool, sign (!b) = -sign b := by
    intro b; cases b <;> norm_num [sign]
  have hnorm : ∀ v : Vertex, Finset.univ.sum (fun i : Fin 4 => (vector v i) ^ 2) = 1 := by
    intro v
    cases v with
    | inl ib =>
      rcases ib with ⟨i, b⟩
      fin_cases i <;> simp [vector, hsign_sq]
    | inr s =>
      rcases s with ⟨b1, b2, b3, b4⟩
      simp only [Fin.sum_univ_four, vector, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have h1 := hsign_sq b1
      have h2 := hsign_sq b2
      have h3 := hsign_sq b3
      have h4 := hsign_sq b4
      nlinarith
  have hanti_vec : ∀ (v : Vertex) (i : Fin 4), vector (antipode v) i = -vector v i := by
    intro v i
    cases v with
    | inl ib =>
      rcases ib with ⟨k, b⟩
      simp only [antipode, vector]
      split_ifs <;> simp [hsign_not]
    | inr s =>
      rcases s with ⟨b1, b2, b3, b4⟩
      fin_cases i <;> simp [antipode, vector, hsign_not] <;> ring
  refine ⟨Vertex, ⊤, fun x => @MeasureTheory.Measure.dirac _ ⊤ x,
    fun v ω => probability (.inr v) ω,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let : MeasurableSpace Vertex := ⊤
    infer_instance
  · intro v
    let : MeasurableSpace Vertex := ⊤
    exact measurable_of_countable _
  · intro v ω
    have hv := hnorm v
    have hω := hnorm ω
    have hplus : 0 ≤ Finset.univ.sum (fun i : Fin 4 => (vector v i + vector ω i) ^ 2) :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hminus : 0 ≤ Finset.univ.sum (fun i : Fin 4 => (vector v i - vector ω i) ^ 2) :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [Fin.sum_univ_four] at hv hω hplus hminus
    change 0 ≤ (1 + Finset.univ.sum (fun i : Fin 4 => vector v i * vector ω i)) / 2 ∧
      (1 + Finset.univ.sum (fun i : Fin 4 => vector v i * vector ω i)) / 2 ≤ 1
    simp only [Fin.sum_univ_four]
    constructor <;> nlinarith
  · intro v ω
    have hanti :
        Finset.univ.sum (fun i : Fin 4 => vector (antipode v) i * vector ω i) =
        -(Finset.univ.sum (fun i : Fin 4 => vector v i * vector ω i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hanti_vec, neg_mul]
    change (1 + Finset.univ.sum (fun i : Fin 4 => vector v i * vector ω i)) / 2 +
      (1 + Finset.univ.sum (fun i : Fin 4 => vector (antipode v) i * vector ω i)) / 2 = 1
    linarith
  · intro x v
    let : MeasurableSpace Vertex := ⊤
    have : MeasurableSingletonClass Vertex := ⟨fun _ => trivial⟩
    rw [MeasureTheory.integral_dirac]
  · intro a b _ _ heq ω
    calc
      _ = evaluate a ω := by
        refine Finset.sum_congr rfl fun e _ => ?_
        cases e <;> rfl
      _ = evaluate b ω := heq ω
      _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        cases e <;> rfl
