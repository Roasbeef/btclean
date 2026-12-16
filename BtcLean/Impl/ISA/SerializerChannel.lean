import BtcLean.Impl.ISA.RV64.EngineResponder

/-!
  # The serializer's empty channel and eight-byte scratch buffer

  The initialized global contains a runtime channel address. We model
  one open buffered channel, initially empty, with no other consumer
  or producer during this call. Its internal representation is private.
  These relations restrict the two nonblocking operations to this path.

  Checked claims:
  * The initialized global differs from the zero BSS word.
  * An empty receive leaves the queue empty and reports failure.
  * Returning the measured eight-byte slice records the same pointer.
-/

namespace BtcLean.Impl.ISA.SerializerChannel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (window)

/-- The runtime owns the nonzero channel handle above the writer table. -/
def channel : Word := window 6 + 1536

/-- The fresh allocation for the fallback slice starts after the handle. -/
def buffer : Word := window 6 + 1664

/-- The handle follows the 32-byte table and is distinct from
the entire eight-byte allocation in this window. -/
theorem addresses :
    channel ≠ 0 ∧ (window 6 + 1408).toNat + 32 ≤ channel.toNat ∧
    channel.toNat < buffer.toNat ∧ buffer.toNat + 8 ≤ (window 7).toNat := by
  decide

variable {m : Memory} {global dst src ch : Word}
  {before after : Option Word} {ok : BitVec 8}

/-- A zero BSS word cannot be used as the initialized channel handle. -/
theorem uninitialized (zero : readLE m global 8 = 0) : readLE m global 8 ≠ channel :=
  fun h => addresses.1 (h.symm.trans zero)

/-- The empty nonblocking receive checks the initialized channel,
the caller's zero destination and the failed operation's queue state. -/
def Receive (m : Memory) (global dst ch : Word)
    (before : Option Word) (ok : BitVec 8) (after : Option Word) : Prop :=
  readLE m global 8 = ch ∧ ch = channel ∧
  readLE m dst 8 = 0 ∧ readLE m (dst + 8) 8 = 0 ∧ readLE m (dst + 16) 8 = 0 ∧
  before = none ∧ ok = 0 ∧ after = before

/-- The initialized empty pool and zero destination admit a failed receive. -/
theorem empty (slot : readLE m global 8 = channel) (arg : ch = channel)
    (head : readLE m dst 8 = 0) (len : readLE m (dst + 8) 8 = 0)
    (cap : readLE m (dst + 16) 8 = 0) : Receive m global dst ch none 0 none :=
  ⟨slot.trans arg.symm, arg, head, len, cap, rfl, rfl, rfl⟩

/-- A receive on this path cannot fill the queue or report success. -/
theorem Receive.miss (h : Receive m global dst ch before ok after) :
    ch ≠ 0 ∧ before = none ∧ ok = 0 ∧ after = none := by
  obtain ⟨_, rfl, _, _, _, rfl, rfl, rfl⟩ := h
  exact ⟨addresses.1, rfl, rfl, rfl⟩

/-- The successful nonblocking send returns the eight-byte allocation
to the same initialized channel and records the actual slice pointer. -/
def Send (m : Memory) (global src ch : Word)
    (before : Option Word) (ok : BitVec 8) (after : Option Word) : Prop :=
  readLE m global 8 = ch ∧ ch = channel ∧
  readLE m src 8 = buffer ∧ readLE m (src + 8) 8 = 8 ∧ readLE m (src + 16) 8 = 8 ∧
  before = none ∧ ok = 1 ∧ after = some (readLE m src 8)

/-- Returning this exact slice to the empty pool records its address. -/
theorem put (slot : readLE m global 8 = channel) (arg : ch = channel)
    (head : readLE m src 8 = buffer) (len : readLE m (src + 8) 8 = 8)
    (cap : readLE m (src + 16) 8 = 8) : Send m global src ch none 1 (some buffer) :=
  ⟨slot.trans arg.symm, arg, head, len, cap, rfl, rfl, congrArg some head.symm⟩

/-- The successful response enqueues the same measured pointer. -/
theorem Send.stored (h : Send m global src ch before ok after) :
    ch ≠ 0 ∧ before = none ∧ ok = 1 ∧ after = some buffer := by
  obtain ⟨_, rfl, head, _, _, rfl, rfl, rfl⟩ := h
  exact ⟨addresses.1, rfl, rfl, congrArg some head⟩

end BtcLean.Impl.ISA.SerializerChannel
