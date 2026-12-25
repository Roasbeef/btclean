import BtcLean.Impl.ISA.UnwindCallSite
import BtcLean.Impl.ISA.UnwindRules

/-!
  # The exception tables of a compiled function

  When C++ code throws, the runtime finds the way out with two tables that
  the compiler emits for each function. The frame record says at each
  instruction where the caller's registers are saved. The exception table
  says for each call where control continues if the call throws.

  Only the parts that occur in the pinned functions are read. For any other
  content the result is `none`, so no rule is ever guessed.
-/

namespace BtcLean.Impl.ISA.Unwind

/-- The tables of one function, with their linked addresses. -/
structure Entry where
  /-- The address of the frame record. -/
  place : Nat
  /-- The frame record. -/
  frame : Array (BitVec 8)
  /-- The address of the record that several frame records share. -/
  commonPlace : Nat
  /-- The shared record. -/
  common : Array (BitVec 8)
  /-- The address of the exception table. -/
  tablePlace : Nat
  /-- The exception table. -/
  table : Array (BitVec 8)

/-- The bytes that the runtime reads for this function, with their
addresses. -/
def Entry.images (e : Entry) : List (Nat × Array (BitVec 8)) :=
  [(e.place, e.frame), (e.commonPlace, e.common), (e.tablePlace, e.table)]

/-- What both tables say about a call that would return to `back`. A landing
is given by its address. The shared record must have the version 1 or 3 and
the format `zPLR` with the alignment 1 for code. The frame record must refer
to the shared record and to the exception table. -/
def Entry.row (e : Entry) (back : Nat) : Option (Landing × Rules) := do
  let (_, shared) ← fixed 8 e.common.toList
  let version :: 0x7a :: 0x50 :: 0x4c :: 0x52 :: 0 :: 1 :: unit :: _ :: 7 :: shared := shared
    | none
  if version ≠ 1 ∧ version ≠ 3 then none
  let (_, bytes) ← fixed 4 e.frame.toList
  let (above, bytes) ← fixed 4 bytes
  if e.place + 4 ≠ e.commonPlace + above then none
  let (start, bytes) ← relative (e.place + 8) bytes
  let (size, bytes) ← fixed 4 bytes
  let 4 :: bytes := bytes | none
  let (table, bytes) ← relative (e.place + 17) bytes
  if table ≠ e.tablePlace ∨ back ≤ start ∨ start + size < back then none
  let offset := back - 1 - start
  let unit := 128 - unit.toNat
  let first ← rules unit shared.length 0 (shared.drop 7) ⟨0, 0, [], 0⟩ []
  let now ← rules unit bytes.length offset bytes first []
  let land ← landing e.table.toList offset
  return (match land with
    | .up => .up
    | .cleanup pad => .cleanup (start + pad)
    | .all pad => .all (start + pad), now)

end BtcLean.Impl.ISA.Unwind
