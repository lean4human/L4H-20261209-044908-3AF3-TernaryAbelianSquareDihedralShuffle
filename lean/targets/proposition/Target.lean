import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-- The contiguous halves have equal length and equal letter multiplicities. -/
def TernaryAbelianShuffle.IsAbelianSquare (word : List (Fin 3)) : Prop :=
  let n := word.length / 2
  word.length = n + n ∧
    ∀ a : Fin 3, (word.take n).count a = (word.drop n).count a

/-- The position read by a rotation or reflection of a half-word. -/
def TernaryAbelianShuffle.dihedralPosition {n : Nat}
    (g : DihedralGroup n) (i : Fin n) : Nat :=
  match g with
  | .r k => (k + (i.val : ZMod n)).val
  | .sr k => (-(k + (i.val : ZMod n))).val

/-- A Boolean assignment partitions all positions into two ordered subsequences. -/
def TernaryAbelianShuffle.IsDihedralShuffleSquare (word : List (Fin 3)) : Prop :=
  ∃ n : Nat, ∃ side : Fin word.length → Bool,
    let left := ((List.finRange word.length).filter side).map word.get
    let right := ((List.finRange word.length).filter (fun i => !side i)).map word.get
    left.length = n ∧ right.length = n ∧ ∃ g : DihedralGroup n,
      (∀ i : Fin n, left.getD i.val 0 = right.getD (dihedralPosition g i) 0) ∨
      (∀ i : Fin n, right.getD i.val 0 = left.getD (dihedralPosition g i) 0)

/-- The abelian-square restriction suggested after Conjecture 2 in arXiv:2308.13882v2. -/
def wishpool_target_prop : Prop :=
  ∀ word : List (Fin 3), TernaryAbelianShuffle.IsAbelianSquare word →
    TernaryAbelianShuffle.IsDihedralShuffleSquare word
