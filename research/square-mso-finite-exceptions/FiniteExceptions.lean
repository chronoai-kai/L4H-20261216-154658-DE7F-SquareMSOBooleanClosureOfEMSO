import Bounded

namespace SquarePictures

/-- A Boolean combination that agrees for every square larger than a fixed
bound can be corrected on the finitely many smaller square pictures. -/
theorem repair_finite_exceptions {a k : ℕ} (p : Sentence37448 a true k 0)
    (bound : ℕ) (large : Combination37448 a)
    (agrees : ∀ n : ℕ, bound < n → ∀ P : Image37448 n n a,
      holds37448 P p Fin.elim0 ↔ eval37448 P large) :
    ∃ q : Combination37448 a, ∀ n : ℕ, 0 < n →
      ∀ P : Image37448 n n a, holds37448 P p Fin.elim0 ↔ eval37448 P q := by
  obtain ⟨small, smallAgrees⟩ := collapse_bounded p bound
  let isLarge := firstOrder (existsRow a bound)
  refine ⟨disjunction (.conj isLarge large) (.conj (.neg isLarge) small),
    fun n positive P => ?_⟩
  have sizeTest : eval37448 P isLarge ↔ bound < n :=
    (eval_firstOrder P _).trans (interpret_existsRow P bound)
  rw [eval_disjunction]
  simp only [eval37448, sizeTest]
  by_cases h : bound < n
  · simpa only [h, true_and, not_true_eq_false, false_and, or_false] using agrees n h P
  · simpa only [h, false_and, not_false_eq_true, true_and, false_or] using
      smallAgrees n positive (Nat.le_of_not_gt h) P

/-- The original conjecture is equivalent to eventual agreement on the
square side length. The bound and the combination may depend on the sentence. -/
theorem target_iff_eventual_agreement :
    wishpool_target_prop ↔
      ∀ a : ℕ, 0 < a → ∀ k : ℕ, ∀ p : Sentence37448 a true k 0,
        ∃ bound : ℕ, ∃ q : Combination37448 a, ∀ n : ℕ, bound < n →
          ∀ P : Image37448 n n a, holds37448 P p Fin.elim0 ↔ eval37448 P q := by
  constructor
  · intro all a positive k p
    obtain ⟨q, agrees⟩ := all a positive k p
    exact ⟨0, q, agrees⟩
  · intro eventual a positive k p
    obtain ⟨bound, q, agrees⟩ := eventual a positive k p
    exact repair_finite_exceptions p bound q agrees

end SquarePictures

#print axioms SquarePictures.target_iff_eventual_agreement
