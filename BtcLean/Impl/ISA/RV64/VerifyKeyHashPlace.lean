import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadCalls

/-!
  # The RV64 Core commitment push

  Use the existing spare-capacity path. The allocator advances
  only for the payload and the reader keeps its own copy.

  Checked claims:
  * The original array holds the fourth payload at the checked depth test.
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

/-- The fourth slot is filled in place. The reader retains its
own vector and the caller passes the depth check at +508. -/
def Placed (ptr address array dst : Word) (hash signature key : List UInt8)
    (u z : State) (reserved : Word → Prop := live) : Prop :=
  let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
  let keep := during (retain reserved items (reader 20) 20) (child sp)
  (∃ y, Eval.Payload.Spare.Via permissions keep respond coreRV64EvalScriptBase
    0x5300 (child sp) array (reader 20) dst 4 hash.length u y ∧
    CheckedTrace permissions y z) ∧
  z.pc = coreRV64EvalScriptBase + 508 ∧ Eval.Payload.Spare.Held u.regs z.regs ∧
  z.regs 24 = -1 ∧ Eval.Payload.Spare.Result keep u.regs array (reader 20) dst 3 4 20
    hash u.mem z.mem

variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- From the reached reader return the payload dispatch allocates
one new payload, copies the commitment and passes the size test. -/
theorem LiteralRead.placeFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : Continued ptr address array hash signature key t w flags outer)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : Reservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    ∃ dst z, Placed ptr address array dst hash signature key u z reserved := by
  have layout := run.layoutFrom cont stack origin done res size
  obtain ⟨alloc, lib⟩ := run.callsFrom cont stack origin supply res size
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

/-- The original reader reaches the fourth item and passes the depth check. -/
theorem LiteralRead.place (run : LiteralRead ptr address array hash signature key w u)
    (cont : Continued ptr address array hash signature key t w)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w)
    (size : hash.length = 20) :
    ∃ dst z, Placed ptr address array dst hash signature key u z :=
  run.placeFrom cont stack origin.history done supply .original size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
