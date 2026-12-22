import BtcLean.Impl.ISA.RV64.VerifyKeyHashPlace

/-!
  # RV64 ownership of the four key-hash slots

  The existing capacity is exactly four slots. Preserve each
  older allocation while publishing the new owned copy.

  Checked claims:
  * The stack holds the signature, key, digest and commitment in order.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Eval.Payload.Sequence (appendDuring installed)
open Core.StackItems (withRegion)

variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Appending the commitment keeps the signature, key and digest
in the first three slots. The new top owns another allocation and
the reader's own copy is independent of all four items. -/
theorem Placed.storeFrom {dst : Word}
    (placed : Placed ptr address array dst hash signature key u z reserved)
    (read : LiteralRead ptr address array hash signature key w u reserved)
    (cont : Continued ptr address array hash signature key t w flags outer)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : Reservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    Store permissions reserved z.mem (sp + 56)
      [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key), (dst, hash)]
      array 4 (reader 20) 20 := by
  have store := read.storeFrom cont res size
  have space := store.contents.2.1.withReader store.contents.2.2 store.reader
  obtain ⟨alloc, _⟩ := read.callsFrom cont stack origin supply res size
  obtain ⟨_, _, _, _, _, _, dstReg, _, regs, _⟩ := cont
  have head := (read.registers regs).1.2.2.2.1.trans dstReg
  obtain ⟨⟨_, path, _⟩, _, _, _, result⟩ := placed
  have fresh := alloc.fresh (by decide) path
  have frame : Span reserved (child sp + -112) 112 := res.span (by decide)
  have root : Span (withRegion reserved (reader 20) 20) (u.regs 9) 24 := by
    rw [head]
    exact (res.span (a := sp + 56) (n := 24) (by decide)).mono
      (fun _ h => .inl h)
  have added := appendDuring result store.contents.1 space.1
    (frame.mono fun _ h => .inl h) root (by rw [head]; exact away (by decide))
    (by omega) space.2.1 fresh
  have header := result.stack
  rw [head] at header
  exact installed (by simp) (by simp) header added space.2.2

/-- The original insertion owns the three items and the pushed commitment. -/
theorem Placed.store {dst : Word}
    (placed : Placed ptr address array dst hash signature key u z)
    (read : LiteralRead ptr address array hash signature key w u)
    (cont : Continued ptr address array hash signature key t w)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w)
    (size : hash.length = 20) :
    Store permissions live z.mem (sp + 56)
      [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key), (dst, hash)]
      array 4 (reader 20) 20 :=
  placed.storeFrom read cont stack origin.history supply .original size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
