import BtcLean.Impl.ISA.RV64.Chain.ByteOrder
import BtcLean.Script.Interpreter.Flags

/-!
  # The map of script flag exceptions in Core

  Core keeps the blocks with other script flags in a `std::map`. This is a
  search tree with the hash as the key. Core reads it with the search for the
  first key that is not below the wanted hash.

  Checked claims:
  * `FlagTree.lookup_lower`: in a tree in order the search finds the entry of
    a hash, if there is one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Script (Flags)
open BtcLean.Impl.Btcd.RiscV (Word)

/-- A search tree of block hashes and flags. Every node has its address. -/
inductive FlagTree where
  /-- The empty tree. -/
  | nil
  /-- A node at address `a` for the hash `key`. -/
  | node (a : Word) (key : Hash256) (flags : Flags) (left right : FlagTree)

/-- The address, the hash and the flags of a node. -/
abbrev FlagRow := Word × Hash256 × Flags

namespace FlagTree

variable {x : Hash256} {t : FlagTree} {best : Option FlagRow}

/-- The address of the first node. It is zero for the empty tree. -/
def root : FlagTree → Word
  | nil => 0#64
  | node a .. => a

/-- The nodes in the order of the keys. -/
def rows : FlagTree → List FlagRow
  | nil => []
  | node a key flags left right => left.rows ++ (a, key, flags) :: right.rows

/-- The keys increase from left to right. -/
def Sorted (t : FlagTree) : Prop :=
  t.rows.Pairwise fun d e => rank d.2.1.bytes < rank e.2.1.bytes

/-- The first node with a key that is not below `x`, or `best`. -/
def lower (x : Hash256) : FlagTree → Option FlagRow → Option FlagRow
  | nil, best => best
  | node a key flags left right, best =>
    if rank key.bytes < rank x.bytes then right.lower x best
    else left.lower x (some (a, key, flags))

/-- The flags of the found node, if it has the key `x`. -/
def found (x : Hash256) (e : FlagRow) : Option Flags :=
  if rank x.bytes < rank e.2.1.bytes then none else some e.2.2

private theorem rank_key {x y : Hash256} (same : rank x.bytes = rank y.bytes) : x = y :=
  Subtype.ext (rank_inj (x.length_val.trans y.length_val.symm) same)

private theorem lookup_find {es : List FlagRow}
    (sorted : es.Pairwise fun d e => rank d.2.1.bytes < rank e.2.1.bytes) :
    (es.map Prod.snd).lookup x =
      (es.find? fun e => decide ¬rank e.2.1.bytes < rank x.bytes).bind (found x) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨above, sorted⟩ := List.pairwise_cons.mp sorted
    rw [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases low : rank e.2.1.bytes < rank x.bytes
    · have other : (x == e.2.1) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact absurd low (Nat.lt_irrefl _)
      simp only [other, low, not_true, decide_false]
      exact ih sorted
    · simp only [low, not_false_eq_true, decide_true, Option.bind_some, found]
      by_cases high : rank x.bytes < rank e.2.1.bytes
      · rw [ite_eq_left high]
        have other : (x == e.2.1) = false := by
          rw [beq_eq_false_iff_ne]
          rintro rfl
          exact absurd high (Nat.lt_irrefl _)
        simp only [other]
        rw [List.lookup_eq_none_iff]
        intro d inside
        obtain ⟨c, mem, rfl⟩ := List.mem_map.mp inside
        have := above c mem
        rw [bne_iff_ne]
        rintro rfl
        omega
      · rw [ite_eq_right high, rank_key (x := x) (y := e.2.1) (by omega)]
        simp

private theorem lower_find (sorted : t.Sorted) :
    t.lower x best =
      (t.rows.find? fun e => decide ¬rank e.2.1.bytes < rank x.bytes).or best := by
  induction t generalizing best with
  | nil => rfl
  | node a key flags left right one two =>
    obtain ⟨first, second, across⟩ := List.pairwise_append.mp sorted
    obtain ⟨_, second⟩ := List.pairwise_cons.mp second
    rw [lower, rows, List.find?_append, List.find?_cons]
    by_cases low : rank key.bytes < rank x.bytes
    · have none : (left.rows.find? fun e => decide ¬rank e.2.1.bytes < rank x.bytes) = none := by
        rw [List.find?_eq_none]
        intro d mem
        have := across d mem _ (.head _)
        simp only [decide_eq_true_eq, not_not]
        exact this.trans low
      rw [ite_eq_left low, two second, none]
      simp [low]
    · rw [ite_eq_right low, one first]
      simp [low]

/-- The search finds the entry of a hash. -/
theorem lookup_lower (sorted : t.Sorted) :
    (t.rows.map Prod.snd).lookup x = (t.lower x none).bind (found x) := by
  rw [lookup_find sorted, lower_find sorted, Option.or_none]

end BtcLean.Impl.ISA.RV64.Chain.FlagTree
