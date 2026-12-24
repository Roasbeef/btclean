import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputsSave
import BtcLean.Impl.ISA.RV64.WireHold

/-!
  # The record loops of the transaction serializer on RV64

  btcEncode walks over the inputs and then over the outputs. Both loops keep
  the position, the address of the table entry and the count in the frame.

  Checked claims:
  * Saving the position keeps the facts of the frame.
  * The signed comparison of two small counters compares the numbers.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (inputCursors)

/-- The state at the test of a loop over `n` table entries from `table`, at
position `j`. -/
structure Loop (p : Permissions) (H : GoHeap) (S : Spot) (link : Word) (first : Memory)
    (tx table : Word) (n j : Nat) (msg : List UInt8) (s : State) : Prop
    extends Hold p H S link first tx msg s where
  /-- The transaction. -/
  body : s.regs 5 = tx
  /-- The count. -/
  count : s.regs 7 = word n
  /-- The address of the entry. -/
  entry : s.regs 6 = table + word (8 * j)
  /-- The position. -/
  index : s.regs 8 = word j
  /-- The saved count. -/
  saved : readLE s.mem (S.sp + 88) 8 = word n

variable {p : Permissions} {H : GoHeap} {S : Spot} {link tx table : Word} {first m heap : Memory}
  {n j : Nat} {msg : List UInt8} {s : State}

/-- The loop state only depends on the registers and the memory. -/
theorem Loop.moved {t : State} (h : Loop p H S link first tx table n j msg s)
    (regs : t.regs = s.regs) (mem : t.mem = s.mem) : Loop p H S link first tx table n j msg t := by
  obtain ⟨pc, r, m⟩ := s
  obtain ⟨qc, r', m'⟩ := t
  obtain rfl : r' = r := regs
  obtain rfl : m' = m := mem
  exact ⟨⟨h.stack, h.thread, h.args, h.flag, h.desk⟩, h.body, h.count, h.entry, h.index, h.saved⟩

/-- The address of the next entry. -/
theorem next_entry : table + word (8 * j) + 8 = table + word (8 * (j + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_succ, word, word, BitVec.ofNat_add]
  rfl

/-- The next position. -/
theorem next_index : word j + 1 = word (j + 1) := (BitVec.ofNat_add (n := 64) j 1).symm

/-- A signed comparison of two small counters. -/
theorem small_lt {a b : Nat} (left : a < 2 ^ 32) (right : b < 2 ^ 32) :
    (word a).toInt < (word b).toInt ↔ a < b := by
  have value {c : Nat} (small : c < 2 ^ 32) : (word c).toInt = c := by
    have eq : (word c).toNat = c := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), eq]
  rw [value left, value right, Int.ofNat_lt]

/-- A slot above the frame is not in the frame. -/
theorem above {sp : Word} {k off w : Nat} (writes : Framed m heap sp k) (high : k ≤ off)
    (fits : off + w ≤ 2 ^ 32) : readLE heap (sp + word off) w = readLE m (sp + word off) w := by
  refine writes _ _ fun i hi => ?_
  have eq : sp + word off + BitVec.ofNat 64 i - sp = word (off + i) := by
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, word, word, BitVec.ofNat_add]
  rw [eq, word, BitVec.toNat_ofNat]
  omega

/-- Saving the position keeps the frame. -/
theorem Loop.save (h : Loop p H S link first tx table n j msg s)
    (mem : m = inputCursors s.mem S.sp (word j) (table + word (8 * j))) :
    Desk p H S 112 56 link first 0 msg m ∧ Args S tx m ∧
      readLE m (S.sp + 88) 8 = word n ∧ readLE m (S.sp + 96) 8 = 0 ∧
      readLE m (S.sp + 80) 8 = word j ∧ readLE m (S.sp + 104) 8 = table + word (8 * j) := by
  subst mem
  have writes : Framed s.mem (inputCursors s.mem S.sp (word j) (table + word (8 * j)))
      S.sp 112 := by
    unfold inputCursors
    iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  refine ⟨h.desk.store (spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl) ?_,
    h.args.kept fun off w high fits => above writes (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · have base : readLE (inputCursors s.mem S.sp (word j) (table + word (8 * j))) (S.sp + 0) 8 =
        readLE s.mem (S.sp + 0) 8 := by
      unfold inputCursors
      simp (disch := decide) only [DisjointRead.read_field]
    rwa [show S.sp + 0 = S.sp from BitVec.add_zero _] at base
  · refine Eq.trans ?_ h.saved
    unfold inputCursors
    simp (disch := decide) only [DisjointRead.read_field]
  · refine Eq.trans ?_ h.flag
    unfold inputCursors
    simp (disch := decide) only [DisjointRead.read_field]
  all_goals
    unfold inputCursors
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.Wire
