import BtcLean.Impl.ISA.RV64.VerifyPairDrop
import BtcLean.Impl.ISA.Core.StackItemsOwned

/-!
  # The RV64 destructor's remaining header range

  The cursor advances by 24 bytes. The linked code compares it
  with the end of the occupied prefix. Only the array release
  uses the separate capacity pointer.

  Checked claims:
  * The stopping cursor does not move as the prefix shrinks.
  * Each nonempty suffix has a readable, aligned first header.
  * When a suffix remains, the linked increment selects its head.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

/-- The stopping cursor has one 24-byte stride per remaining item. -/
def stackEnd (slot : Word) (items : Items) : Word :=
  slot + word (24 * items.length)

/-- The end address is unchanged when advancing one header. -/
theorem stackEnd_cons (slot : Word) (item : Word × List UInt8) (rest : Items) :
    stackEnd slot (item :: rest) = stackEnd (slot + 24) rest := by
  rw [stackEnd, stackEnd, List.length_cons, Nat.mul_succ, Nat.add_comm, word, word,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- A nonempty suffix occupies a consecutive readable range in the
array. The live predicate here includes the entire header allocation. -/
structure Pending (p : Permissions) (keep : Word → Prop) (m : Memory)
    (slot : Word) (items : Items) : Prop where
  /-- Each element is separate from the headers and the later payloads. -/
  owned : Owned keep p.readable p.writable items
  /-- The occupied headers and the payloads represent the given list. -/
  entries : Contents m slot items
  /-- The cursor is aligned for word loads. -/
  aligned : slot.toNat % 8 = 0
  /-- The one-past pointer of the occupied prefix is representable. -/
  fits : slot.toNat + 24 * items.length < 2 ^ 64
  /-- The occupied slots are readable. -/
  read : Span p.readable slot (24 * items.length)
  /-- Each runtime response preserves the remaining headers. -/
  held : Span keep slot (24 * items.length)

variable {keep : Word → Prop} {m : Memory}

/-- The current header and its capacity field admit aligned loads.
The loop cannot exit at this header while it still has an item. -/
theorem Pending.access (h : Pending p keep m slot ((ptr, bytes) :: rest)) :
    DataAccess p.readable slot 8 ∧ DataAccess p.readable (slot + 16) 8 ∧
    slot ≠ stackEnd slot ((ptr, bytes) :: rest) := by
  have span := h.read
  rw [List.length_cons] at span
  refine ⟨⟨h.aligned, ?_⟩, Spend.rvSlot span h.aligned (by change 16 + 8 ≤ _; omega)
    (by decide) (by decide), ?_⟩
  · simpa using span.field 0 8 (by omega)
  intro eq
  have fit := h.fits
  rw [List.length_cons] at fit
  have same := congrArg BitVec.toNat eq
  have small : 24 * (rest.length + 1) < 2 ^ 64 := by omega
  rw [stackEnd, List.length_cons, BitVec.toNat_add, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fit] at same
  omega

/-- After one delete the linked increment loads the next non-null
pointer from the advanced cursor instead of exiting the loop. -/
theorem Pending.advance (h : Pending p keep t.mem (slot + 24) ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp guard canary r t.mem)
    (pc : t.pc = base + 448) (state : Leaving r sp guard verdict t.regs)
    (cur : t.regs 8 = slot)
    (last : t.regs 9 = stackEnd (slot + 24) ((ptr, bytes) :: rest)) :
    CheckedArrives p t (SelectedPayload base sp guard verdict (slot + 24)
      (stackEnd (slot + 24) ((ptr, bytes) :: rest)) ptr r t.mem) := by
  obtain ⟨loc, rs, out⟩ := t
  dsimp only at pc state cur last env h
  subst loc
  obtain ⟨u, path, dest, same, held, start, stop, data⟩ :=
    destroyNext env.code.1 state cur last h.access.2.2 h.access.1 h.entries.head.1.1 env.code.2.1
  rw [ite_eq_right h.owned.head.2.1.1] at dest
  exact ⟨u, path, dest, same, held, start, stop, data⟩

end BtcLean.Impl.ISA.RV64.Verify
