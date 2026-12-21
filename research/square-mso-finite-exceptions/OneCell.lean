import Target
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace SquarePictures

def firstOrder {a : ℕ} (matrix : Matrix37448 a 0 0) : Combination37448 a :=
  .atom (.block 0 (.body matrix))

theorem eval_firstOrder {a n : ℕ} (P : Image37448 n n a) (matrix : Matrix37448 a 0 0) :
    eval37448 P (firstOrder matrix) ↔ interpret37448 P Fin.elim0 matrix Fin.elim0 := by
  change (∃ V : Fin 0 → Set (Cell37448 n n),
    interpret37448 P (Fin.addCases V Fin.elim0) matrix Fin.elim0) ↔ _
  have same (V : Fin 0 → Set (Cell37448 n n)) :
      (fun i : Fin 0 => Fin.addCases V (Fin.elim0 : Fin 0 → Set (Cell37448 n n)) i) =
        (Fin.elim0 : Fin 0 → Set (Cell37448 n n)) := Subsingleton.elim _ _
  simp only [same, exists_const]

def anyLetter {a : ℕ} : List (Fin a) → Combination37448 a
  | [] => firstOrder (.neg (.someCell (.same 0 0)))
  | c :: rest =>
      .neg (.conj (.neg (firstOrder (.someCell (.ink 0 c)))) (.neg (anyLetter rest)))

theorem anyLetter_at_one {a : ℕ} (P : Image37448 1 1 a) (letters : List (Fin a)) :
    eval37448 P (anyLetter letters) ↔ P (0, 0) ∈ letters := by
  classical
  induction letters with
  | nil =>
      simp only [anyLetter, eval_firstOrder, interpret37448, List.not_mem_nil, iff_false]
      exact fun missing => missing ⟨(0, 0), trivial⟩
  | cons c rest ih =>
      simp only [anyLetter, eval37448, eval_firstOrder, interpret37448, ih, List.mem_cons]
      have atom : (∃ x : Cell37448 1 1, P (Fin.cases x Fin.elim0 0) = c) ↔ P (0, 0) = c := by
        constructor
        · rintro ⟨x, found⟩
          have equal : x = (0, 0) := Subsingleton.elim _ _
          subst x
          exact found
        · intro found
          exact ⟨(0, 0), found⟩
      rw [atom]
      tauto

theorem collapse_at_one {a k : ℕ} (p : Sentence37448 a true k 0) :
    ∃ q : Combination37448 a, ∀ P : Image37448 1 1 a,
      holds37448 P p Fin.elim0 ↔ eval37448 P q := by
  classical
  let accepts : Fin a → Prop := fun c =>
    holds37448 (fun _ : Cell37448 1 1 => c) p Fin.elim0
  let letters := (Finset.univ.filter accepts).toList
  refine ⟨anyLetter letters, fun P => ?_⟩
  rw [anyLetter_at_one]
  have constant : P = fun _ => P (0, 0) := by
    funext x
    exact congrArg P (Subsingleton.elim _ _)
  have equal : holds37448 P p Fin.elim0 ↔ accepts (P (0, 0)) := by
    unfold accepts
    conv_lhs => rw [constant]
  simpa [letters] using equal

end SquarePictures

#print axioms SquarePictures.collapse_at_one
