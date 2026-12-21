import Target
import Mathlib.Tactic

namespace SquarePictures

def rowAddress (a : ℕ) : {r : ℕ} → ℕ → Fin r → Matrix37448 a 0 r
  | _, 0, v => .neg (.someCell (.down 0 v.succ))
  | _, i + 1, v => .someCell (.conj (.down 0 v.succ) (rowAddress a i 0))

def columnAddress (a : ℕ) : {r : ℕ} → ℕ → Fin r → Matrix37448 a 0 r
  | _, 0, v => .neg (.someCell (.right 0 v.succ))
  | _, i + 1, v => .someCell (.conj (.right 0 v.succ) (columnAddress a i 0))

theorem interpret_rowAddress {h w a : ℕ} (P : Image37448 h w a) :
    ∀ (i : ℕ) {r : ℕ} (v : Fin r) (environment : Fin r → Cell37448 h w),
      interpret37448 P Fin.elim0 (rowAddress a i v) environment ↔
        (environment v).1.val = i := by
  intro i
  induction i with
  | zero =>
    intro r v environment
    change (¬ ∃ x : Cell37448 h w, x.2 = (environment v).2 ∧
      x.1.val + 1 = (environment v).1.val) ↔ (environment v).1.val = 0
    constructor
    · intro no
      by_contra! nonzero
      let x : Cell37448 h w :=
        (⟨(environment v).1.val - 1, by have := (environment v).1.isLt; omega⟩, (environment v).2)
      apply no
      exact ⟨x, rfl, by dsimp [x]; omega⟩
    · rintro boundary ⟨x, _, equal⟩
      omega
  | succ i ih =>
    intro r v environment
    change (∃ x : Cell37448 h w, (x.2 = (environment v).2 ∧
      x.1.val + 1 = (environment v).1.val) ∧
        interpret37448 P Fin.elim0 (rowAddress a i 0) (Fin.cases x environment)) ↔
        (environment v).1.val = i + 1
    simp only [ih, Fin.cases_zero]
    constructor
    · rintro ⟨x, ⟨_, next⟩, previous⟩
      omega
    · intro coordinate
      let x : Cell37448 h w :=
        (⟨i, by have := (environment v).1.isLt; omega⟩, (environment v).2)
      exact ⟨x, ⟨rfl, coordinate.symm⟩, rfl⟩

theorem interpret_columnAddress {h w a : ℕ} (P : Image37448 h w a) :
    ∀ (i : ℕ) {r : ℕ} (v : Fin r) (environment : Fin r → Cell37448 h w),
      interpret37448 P Fin.elim0 (columnAddress a i v) environment ↔
        (environment v).2.val = i := by
  intro i
  induction i with
  | zero =>
    intro r v environment
    change (¬ ∃ x : Cell37448 h w, x.1 = (environment v).1 ∧
      x.2.val + 1 = (environment v).2.val) ↔ (environment v).2.val = 0
    constructor
    · intro no
      by_contra! nonzero
      let x : Cell37448 h w :=
        ((environment v).1, ⟨(environment v).2.val - 1, by have := (environment v).2.isLt; omega⟩)
      apply no
      exact ⟨x, rfl, by dsimp [x]; omega⟩
    · rintro boundary ⟨x, _, equal⟩
      omega
  | succ i ih =>
    intro r v environment
    change (∃ x : Cell37448 h w, (x.1 = (environment v).1 ∧
      x.2.val + 1 = (environment v).2.val) ∧
        interpret37448 P Fin.elim0 (columnAddress a i 0) (Fin.cases x environment)) ↔
        (environment v).2.val = i + 1
    simp only [ih, Fin.cases_zero]
    constructor
    · rintro ⟨x, ⟨_, next⟩, previous⟩
      omega
    · intro coordinate
      let x : Cell37448 h w :=
        ((environment v).1, ⟨i, by have := (environment v).2.isLt; omega⟩)
      exact ⟨x, ⟨rfl, coordinate.symm⟩, rfl⟩

/-- An unquantified letter test at a specified cell, with the cell bound
internally by first-order quantification. -/
def letterAt {a : ℕ} (row col : ℕ) (letter : Fin a) : Matrix37448 a 0 0 :=
  .someCell (.conj (.conj (rowAddress a row 0) (columnAddress a col 0)) (.ink 0 letter))

theorem interpret_letterAt {h w a : ℕ} (P : Image37448 h w a)
    (row col : ℕ) (letter : Fin a) :
    interpret37448 P Fin.elim0 (letterAt row col letter) Fin.elim0 ↔
      ∃ x : Cell37448 h w, x.1.val = row ∧ x.2.val = col ∧ P x = letter := by
  simp only [letterAt, interpret37448, interpret_rowAddress, interpret_columnAddress,
    Fin.cases_zero, and_assoc]

end SquarePictures

#print axioms SquarePictures.interpret_letterAt
