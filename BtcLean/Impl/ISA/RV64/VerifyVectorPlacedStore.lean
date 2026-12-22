import BtcLean.Impl.ISA.RV64.VerifyKeyHashPlacedStore
import BtcLean.Impl.ISA.RV64.VerifyVectorPlace
import BtcLean.Impl.ISA.RV64.EvalVectorSafe

/-!
  # Ownership after installing the commitment

  Checked claims:
  * All four slots, the reader and their nonempty payloads are separately owned.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {z w u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (withRegion)
variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Appending the commitment keeps the signature, key and digest
in the first three slots. The new top owns another allocation and
the reader's own copy is independent of all four items. -/
theorem Placed.vectorStoreFrom {dst : Word}
    (placed : Placed ptr address array dst hash signature key u z reserved)
    (read : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    Eval.Payload.Initial.Slots permissions reserved z.mem (sp + 56)
      [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key), (dst, hash)]
      array 4 (reader 20) 20 := by
  have store := read.vectorStoreFrom cont res size
  have space := store.contents.2.1.withReader store.contents.2.2 store.reader
  obtain ⟨alloc, _⟩ := read.vectorCallsFrom cont stack origin supply res size
  obtain ⟨_, _, _, _, _, _, dstReg, _, regs, _⟩ := cont
  have head := (read.registers regs).1.2.2.2.1.trans dstReg
  obtain ⟨⟨_, path, _⟩, _, _, _, result⟩ := placed
  have fresh := alloc.fresh (by decide) path
  have frame : Span reserved (child sp + -112) 112 := res.span (by decide)
  have root : Span (withRegion reserved (reader 20) 20) (u.regs 9) 24 := by
    rw [head]
    exact (res.span (a := sp + 56) (n := 24) (by decide)).mono
      (fun _ h => .inl h)
  have added := Eval.Payload.Sequence.appendVector result store.contents.1 space.1
    (frame.mono fun _ h => .inl h) root (by rw [head]; exact away (by decide))
    (by omega) space.2.1 fresh
  have header := result.stack
  rw [head] at header
  exact Eval.Payload.Initial.installedSlots (by simp) (by simp) header added space.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
