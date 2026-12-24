import BtcLean.Impl.ISA.X86.VerifyUnlockHashRelease

/-!
  # The published x86-64 third slot

  The caller changes the occupied end and the third slot's end.
  A separate spill at +56 records the old occupied end. The local
  vector's delete pushes a link below RSP.

  Checked claims:
  * The occupied prefix is exactly three items in a four-slot array.
  * The new 20-byte slot holds the independently computed digest.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

variable {released after : State} {a : Word} {n : Nat}

/-- A read outside the two end stores, old end spill and saved
link sees the same bytes after publication and release. -/
theorem Released.readAt
    (h : Released signature key ptr address array fresh copied released after)
    (low : DisjointRead (sp - 8) 8 a n)
    (spill : DisjointRead (sp + 56#64) 8 a n)
    (main : DisjointRead (sp + 1984#64 + 8) 8 a n)
    (slot : DisjointRead (array + 48#64 + 8) 8 a n) :
    readLE after.mem a n = readLE copied.mem a n := by
  rw [h.mem, Eval.Hash.stackUpdate, low.read_store, main.read_store,
    spill.read_store, slot.read_store]

/-- The stack end advances from slot two to slot three. The start
and four-slot capacity survive. -/
theorem Released.header
    (h : Released signature key ptr address array fresh copied released after)
    (stack : MainStack permissions live copied.mem sp array 4 [(ptr, signature), (address, key)]) :
    Core.Output.Header after.mem (sp + 1984#64) array (array + 72#64) (array + 96#64) := by
  have low : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have spill : DisjointRead (sp + 56#64) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have slot : DisjointRead (array + 48#64 + 8) 8 (sp + 1984#64) 24 :=
    ((stack.apart (held (by decide))).field 48 24 (by decide)).flip.storeField 8 8 (by decide)
  rw [h.mem, Eval.Hash.stackUpdate]
  have before := stack.header.after (out := storeLE 8
    (storeLE 8 copied.mem (array + 48#64 + 8) (fresh + 20)) (sp + 56#64) (array + 48#64))
    (fun i hi => ((spill.field i 8 hi).read_store ..).trans ((slot.field i 8 hi).read_store ..))
  rw [BitVec.add_assoc array 48#64 24, show (48#64 + 24) = 72#64 from rfl]
  exact (before.setFinish _).after fun i hi => (low.field i 8 hi).read_store ..

/-- The spare slot's end now equals its limit and its 20 owned
bytes contain HASH160 of the original unlocking key. -/
theorem Released.itemAt
    (h : Released signature key ptr address array fresh copied released after)
    (transfer : Transferred signature key ptr address array fresh stub copied)
    (slots : array = headers 4) (ptrEq : fresh = payload 2) :
    Core.Output.Holds after.mem (array + 48#64) fresh (fresh + 20#64)
      (Hash160.hash160 key) := by
  subst array fresh
  refine ⟨?_, ?_⟩
  · rw [h.mem, Eval.Hash.stackUpdate, Hash160.hash160_length, show word 20 = 20 from rfl]
    have low : DisjointRead (sp - 8) 8 (headers 4 + 48#64) 24 :=
      separate (by decide) (by decide) (by decide)
    have spill : DisjointRead (sp + 56#64) 8 (headers 4 + 48#64) 24 :=
      separate (by decide) (by decide) (by decide)
    have main : DisjointRead (sp + 1984#64 + 8) 8 (headers 4 + 48#64) 24 :=
      separate (by decide) (by decide) (by decide)
    apply (transfer.header.setFinish _).after
    intro i hi
    rw [(low.field i 8 hi).read_store, (main.field i 8 hi).read_store,
      (spill.field i 8 hi).read_store]
  intro i hi
  have bound : i + 1 ≤ 20 := hi.trans_le (Hash160.hash160_length key).le
  have low : DisjointRead (sp - 8) 8 (payload 2) 20 :=
    separate (by decide) (by decide) (by decide)
  have spill : DisjointRead (sp + 56#64) 8 (payload 2) 20 :=
    separate (by decide) (by decide) (by decide)
  have main : DisjointRead (sp + 1984#64 + 8) 8 (payload 2) 20 :=
    separate (by decide) (by decide) (by decide)
  have slot : DisjointRead (headers 4 + 48#64 + 8) 8 (payload 2) 20 :=
    separate (by decide) (by decide) (by decide)
  have eq := h.readAt (low.field i 1 bound) (spill.field i 1 bound)
    (main.field i 1 bound) (slot.field i 1 bound)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (transfer.digest i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The released key copy supplies the array and payload identities. -/
theorem Released.item
    (h : Released signature key ptr address array fresh copied released after)
    (transfer : Transferred signature key ptr address array fresh stub copied)
    (base : Dropped signature key ptr address array fresh result returned) :
    Core.Output.Holds after.mem (array + 48#64) fresh (fresh + 20#64)
      (Hash160.hash160 key) :=
  h.itemAt transfer base.slots base.dup

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
