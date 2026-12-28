import BtcLean.Consensus.Pow.Work
import BtcLean.Impl.ISA.RV64.Chain.Go.BigAt
import BtcLean.Impl.ISA.RV64.Chain.Go.NodeAt

/-!
  # A block chain of btcd in memory

  The nodes of the block index are linked through their parents. The list of
  headers starts with the last block and ends with the genesis block. This is
  the order in which the consensus model has them.

  Each node may also point to an ancestor further down. The function
  getAncestorHeight gives its height.

  Checked claims:
  * `ChainAt.drop`: following the parents gives the chain without its last
    blocks.
  * `back_add`: the steps along the parents add up.
  * `ChainAt.nil_iff`: only the nil pointer has an empty chain.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow

/-- The height of the ancestor that a node at height `n` points to. The two
lowest ones in the binary form of the height become zeros. -/
def skipHeight (n : Nat) : Nat := (n &&& (n - 1)) &&& ((n &&& (n - 1)) - 1)

/-- The node `k` steps behind the node at `a`. -/
def back (S : Given) : Word → Nat → Word
  | a, 0 => a
  | a, k + 1 => back S (readLE S.start a 8) k

/-- The node at `a` is the last block of the chain with these headers. -/
def ChainAt (G : Program) (S : Given) : Word → List BlockHeader → Prop
  | a, [] => a = 0#64
  | a, h :: rest => NodeAt G S a h rest.length ∧ ChainAt G S (readLE S.start a 8) rest ∧
      (readLE S.start (a + 8#64) 8 = 0#64 ∨
        readLE S.start (a + 8#64) 8 = back S a (rest.length - skipHeight rest.length)) ∧
      ∃ d len cap, BigAt G S (readLE S.start (a + 48#64) 8) d len cap (chainWork (h :: rest))

/-- The address of the methods of a node for the interface HeaderCtx. -/
abbrev nodeTable : Word := 0x5edb28#64

/-- The interface value with the words `t` and `a` holds the last block of a
chain. It is nil for the empty chain. -/
def CtxAt (G : Program) (S : Given) (t a : Word) (l : List BlockHeader) : Prop :=
  ChainAt G S a l ∧ t = if l = [] then 0#64 else nodeTable

variable {G : Program} {S : Given} {a : Word} {l : List BlockHeader}

/-- Following the parents removes the last blocks. -/
theorem ChainAt.drop (h : ChainAt G S a l) {k : Nat} (le : k ≤ l.length) :
    ChainAt G S (back S a k) (l.drop k) := by
  induction k generalizing a l with
  | zero => exact h
  | succ k ih =>
    cases l with
    | nil => cases le
    | cons head rest => exact ih h.2.1 (Nat.le_of_succ_le_succ le)

/-- Only the nil pointer has an empty chain. -/
theorem ChainAt.nil_iff (h : ChainAt G S a l) : a = 0#64 ↔ l = [] := by
  cases l with
  | nil => exact ⟨fun _ => rfl, fun _ => h⟩
  | cons head rest => exact ⟨fun nil => absurd nil h.1.some, fun no => by cases no⟩

/-- Two walks along the parents make one walk. -/
theorem back_add (a : Word) (j k : Nat) : back S a (j + k) = back S (back S a j) k := by
  induction j generalizing a with
  | zero => rw [Nat.zero_add, back]
  | succ j ih => rw [Nat.add_right_comm, back, back, ih]

/-- One more step along the parents. -/
theorem back_next (a : Word) (k : Nat) : readLE S.start (back S a k) 8 = back S a (k + 1) := by
  rw [back_add, back, back]

/-- The height of the skip is below the height of the node. -/
theorem skipHeight_lt {n : Nat} (pos : 0 < n) : skipHeight n < n := by
  have one : n &&& (n - 1) ≤ n - 1 := Nat.and_le_right
  have two : skipHeight n ≤ n &&& (n - 1) := Nat.and_le_left
  omega

end BtcLean.Impl.ISA.RV64.Go
