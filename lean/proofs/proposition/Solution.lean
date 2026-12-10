import Target
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open TernaryAbelianShuffle

private def witness : List (Fin 3) := [0, 2, 1, 1, 0, 1, 2, 1, 0, 0]

private theorem abelianWitness : IsAbelianSquare witness := by
  unfold IsAbelianSquare
  decide

-- The finite certificate uses the method for the unrestricted even-word
-- conjecture in TrureTuring's DihedralTernaryCounterexample at
-- b1707ce5a6f742cff9670a1de413cdbc1ff84620, with a new abelian-square witness.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem noFiveSplit :
    ∀ side : Fin witness.length → Bool,
      let left := ((List.finRange witness.length).filter side).map witness.get
      let right := ((List.finRange witness.length).filter (fun i => !side i)).map witness.get
      left.length = 5 → right.length = 5 →
      ∀ g : DihedralGroup 5,
        ¬ ((∀ i : Fin 5, left.getD i.val 0 = right.getD (dihedralPosition g i) 0) ∨
           (∀ i : Fin 5, right.getD i.val 0 = left.getD (dihedralPosition g i) 0)) := by
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨n, side, hleft, hright, g, hmatch⟩ := h witness abelianWitness
  have total : (((List.finRange witness.length).filter side).map witness.get).length +
      (((List.finRange witness.length).filter (fun i => !side i)).map witness.get).length =
      witness.length := by
    simp only [List.length_map]
    simpa only [List.length_finRange] using
      (List.length_eq_length_filter_add (l := List.finRange witness.length) side).symm
  rw [hleft, hright] at total
  have hn : n = 5 := by
    change n + n = 10 at total
    omega
  cases hn
  exact noFiveSplit side hleft hright g hmatch
