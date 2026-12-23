import BtcLean.Impl.ISA.RV64.VerifyZeroKeyLiteral

/-!
  # Pushing the commitment after hashing an empty key

  Checked claims:
  * The allocated commitment and digest occupy distinct payload slots.
  * The reader retains a separate buffer through the depth test.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

open VerifySequenceFixture (kept)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {w u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protectSpan)
open Eval.Payload.Sequence (retain retainedSpan)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open Eval.Payload.Sequence (SpareNew)
variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The memmove call target and its linked stub survive stack
publication and the read of the twenty commitment bytes. -/
theorem LiteralRead.emptyMoveFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    Memmove.Resolved permissions 0 0x5300 u.mem := by
  obtain ⟨code, ex, read, target, bit⟩ := origin.move size
  have loaded := stack.mapped (kept (by decide)) (away (by decide)) (away (by decide)) code
  obtain ⟨_, _, mem, _, _, _, _, _, regs, _⟩ := cont
  have same := stack.read (kept (a := coreRV64MemmoveSlot) (n := 8) (by decide))
    (away (by decide)) (away (by decide))
  rw [← mem] at loaded same
  obtain ⟨path, _, _, keep, _⟩ := run
  rw [regs.1.1] at keep
  refine ⟨Eval.Numeric.ViaNew.mapped path loaded ex (protectSpan (res.span (by decide))),
    ex, read, ?_, bit⟩
  exact (Kept.external keep (protectSpan (res.span (by decide))) (away (by decide))
    (away (by decide))).trans (same.trans target)

/-- The original heap service now handles the fourth payload.
The array stays in place and memmove copies the full commitment. -/
theorem LiteralRead.emptyCallsFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    let owned := retain reserved items (reader 20) 20
    SpareNew permissions owned respond coreRV64EvalScriptBase (child sp) array 4 hash.length u ∧
    Eval.Payload.Spare.Library permissions (during owned (child sp))
      respond 0 0x5300 array 4 hash.length u.mem := by
  have resolved := run.emptyMoveFrom cont stack origin res size
  obtain ⟨_, _, _, _, _, _, _, _, regs, _⟩ := cont
  have top := (run.registers regs).1.1
  obtain ⟨_, _, _, insert⟩ := supply
  obtain ⟨_, _, req⟩ := insert (reader 20) u run.1
  rw [Eval.Payload.Sequence.InsertHeap, ite_eq_right (by decide), top] at req
  rw [size]
  exact ⟨req.1, fun many => ⟨resolved,
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)),
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)), req.2 many⟩⟩

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {z w u y t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- From the reached reader return the payload dispatch allocates
one new payload, copies the commitment and passes the size test. -/
theorem LiteralRead.emptyPlaceFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (done : VectorHashed signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    ∃ dst z, Placed ptr address array dst hash signature key u z reserved := by
  have layout := run.emptyLayoutFrom cont stack origin done res size
  obtain ⟨alloc, lib⟩ := run.emptyCallsFrom cont stack origin supply res size
  obtain ⟨_, _, _, _, _, _, _, _, regs, _⟩ := cont
  have state := run.registers regs
  have top := state.1.1
  have parse : Script.Token.read 20 (hash ++ [136, 172]) = some (⟨20, hash⟩, [136, 172]) := by
    have read := Script.Token.read_pushEncoding (data := hash) (by omega) [136, 172]
    rw [size] at read
    exact read
  obtain ⟨_, pc, _, _, ok, opcode, _⟩ := run
  rw [regs.1.1] at opcode
  obtain ⟨site, rs, heap⟩ := u
  dsimp only at pc
  subst site
  obtain ⟨dst, y, path, _, check, result⟩ :=
    Eval.Payload.sparePush (bias := 0) (fn := 0x5300) (response := respond) layout ok
      state.2.1 state.2.2.2.1 (by rw [top]; exact opcode) parse (by simp [size])
      (by simp [size]) (by rw [top]; exact alloc.request) lib
  obtain ⟨z, tail, atEnd, held, active, _, placed⟩ :=
    Eval.Payload.spareLimit layout path check result
  rw [top] at path
  exact ⟨dst, z, ⟨y, path, tail⟩, atEnd, held, active, placed⟩

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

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
theorem Placed.emptyStoreFrom {dst : Word}
    (placed : Placed ptr address array dst hash signature key u z reserved)
    (read : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    Eval.Payload.Initial.Slots permissions reserved z.mem (sp + 56)
      [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key), (dst, hash)]
      array 4 (reader 20) 20 := by
  have store := read.vectorStoreFrom cont res size
  have space := store.contents.2.1.withReader store.contents.2.2 store.reader
  obtain ⟨alloc, _⟩ := read.emptyCallsFrom cont stack origin supply res size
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

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
