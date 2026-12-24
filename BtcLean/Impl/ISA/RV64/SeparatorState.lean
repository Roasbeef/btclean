import BtcLean.Impl.ISA.RV64.SeparatorHead

/-!
  # The loop states of RV64 removeOpcodeRaw

  The loop passes through its head and through the return of the tokenizer.
  Each state couples the registers and the saved words with the removal
  invariant on the script bytes. The output buffer exists only after the
  first separator.

  Checked claims:
  * Writes in the stack area keep the output buffer.
  * Changes that spare the bytes in use keep the memory facts.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- The words that the loop saves before the tokenizer call. -/
structure Locals (sp buf : Word) (size pos len : Nat) (changed : Bool) (m : Memory) : Prop where
  /-- The output pointer. -/
  buf : readLE m (sp + 176) 8 = buf
  /-- The boundary before the call. -/
  last : signed32 (readLE m (sp + 52) 4) = (pos : Int)
  /-- The output length. -/
  len : changed = true → readLE m (sp + 56) 8 = word len
  /-- The output capacity. -/
  room : changed = true → readLE m (sp + 64) 8 = word size

variable {p : Permissions} {H : GoHeap} {c : Call} {code out : List UInt8}
  {m old heap : Memory} {size : Nat} {changed : Bool} {buf x : Word}

/-- A free byte lies outside the stack area. -/
theorem Owned.off (owned : Owned H m c size) (free : ¬H.live m x) : c.Off x := by
  unfold Call.Off
  by_contra! inside
  have bad := owned.area.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact free bad

/-- A step in the stack area keeps the runtime's view. -/
theorem Owned.quiet (owned : Owned H old c size) (writes : Changes c.writes m heap) :
    H.Grown 0 m heap :=
  .plain fun x mine => writes x (Call.off_outside (owned.records x mine))

/-- A step in the stack area keeps the output. -/
theorem Output.after (h : Output p H old buf size out changed m) (owned : Owned H old c size)
    (room : out.length ≤ size) (writes : Changes c.writes m heap) :
    Output p H old buf size out changed heap where
  mode := h.mode
  read := h.read
  write := h.write
  fresh := h.fresh
  live yes i hi := (Owned.quiet owned writes).live _ (h.live yes i hi)
  grown := by simpa using h.grown.trans (owned.quiet writes)
  stored yes i hi := (writes _ (Call.off_outside (owned.off
    (h.fresh yes i (hi.trans_le room))))).trans (h.stored yes i hi)

/-- A change that spares all safe bytes keeps the memory facts. -/
theorem Held.spared (held : Held c code m) (owned : Owned H old c code.length)
    (same : ∀ x, H.Safe c.sp old x → heap x = m x) : Held c code heap := by
  refine held.kept same owned.reads ?_ ?_ owned.code
  · simpa using owned.frame.field 0 8 (by decide)
  exact owned.frame.field 200 25 (by decide)

end BtcLean.Impl.ISA.RV64.Separators
