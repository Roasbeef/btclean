import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadCommitment

/-!
  # The RV64 Core stack after reading the commitment

  The reader allocates an independent vector. Its protected set
  includes all live item payloads and the entire header array.

  Checked claims:
  * The interpreter keeps the opcode position through the call.
  * All three existing stack items retain their values and ownership.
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

variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}

/-- Extending the set of live bytes must keep all three active
items separate from the additional region. -/
def Reservation (reserved : Word → Prop) (ptr address array : Word)
    (signature key : List UInt8) : Prop :=
  let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
  (∀ a, live a → reserved a) ∧
    ∀ {mem regs}, Eval.Payload.Sequence.Inherited permissions live mem regs items array 4 →
      Eval.Payload.Sequence.Inherited permissions reserved mem regs items array 4

/-- All original live spans remain protected by the reservation. -/
theorem Reservation.span (res : Reservation reserved ptr address array signature key)
    {a : Word} {n : Nat} (fit : a.toNat + n ≤ 0x1000000) : Span reserved a n :=
  (kept fit).mono res.1

/-- The clear-flag path keeps the original live region. -/
theorem Reservation.original : Reservation live ptr address array signature key :=
  ⟨fun _ h => h, fun h => h⟩

/-- The reached reader returns with all of the interpreter's
live registers, including the position of the commitment push. -/
theorem LiteralRead.registers
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (regs : Registers r (child sp) (0x10000 + 25) 2 w.regs) :
    Registers r (child sp) (0x10000 + 25) 2 u.regs := by
  obtain ⟨⟨top, gp, tp, obj, script, err⟩, ver, idx, active, last⟩ := regs
  obtain ⟨_, st, g, th, _, stk, loc, status, _, _, version, pos, flag, _, _, endReg⟩ :=
    run.2.2.1
  exact ⟨⟨st.trans top, g.trans gp, th.trans tp, stk.trans obj, loc.trans script,
    status.trans err⟩, version.trans ver, pos.trans idx, flag.trans active, endReg.trans last⟩

/-- The checked reader updates its own vector and slots, preserving
the stack header, its three occupied slots and all their payloads. -/
theorem LiteralRead.storeFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : Continued ptr address array hash signature key t w flags outer)
    (res : Reservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    Store permissions reserved u.mem (sp + 56) items array 4 (reader 20) 20 := by
  obtain ⟨_, _, _, _, _, _, dst, _, regs, stack, _⟩ := cont
  have stack := res.2 stack
  obtain ⟨_, _, keep, _, _, _, fresh, _⟩ := run.2
  rw [regs.1.1] at keep
  change Core.Heap.Fresh _ _ _ _ _ _ hash.length at fresh
  rw [size] at fresh
  have child : Span reserved (child sp + -112) 112 := res.span (by decide)
  have frame : Span reserved (Verify.child sp) 1744 := res.span (by decide)
  have vec : Span reserved (sp + 56) 24 := res.span (by decide)
  obtain ⟨contents, owned, slots⟩ := stack.contents
  have head := stack.header
  rw [dst] at head
  refine ⟨stack.pos, stack.fits, Kept.header keep (protectSpan vec) (away (by decide))
    (away (by decide)) head, ⟨contents.after (Core.StackItems.headersOfReads ?_)
      (owned.protectedReads ?_), owned, slots⟩, fresh⟩
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 stack.fits)
    exact Kept.external keep ((regionSpan _ slots.2.1.1).field _ _ bound)
      ((slots.apart (prior _ child)).flip.field _ _ bound)
      ((slots.apart (prior _ frame)).flip.field _ _ bound)
  exact fun _ _ span gap =>
    Kept.external keep (span.mono fun _ hx => .inl hx) (gap _ _ child) (gap _ _ frame)

/-- The original reader preserves the active stack under clear flags. -/
theorem LiteralRead.store (run : LiteralRead ptr address array hash signature key w u)
    (cont : Continued ptr address array hash signature key t w)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    Store permissions live u.mem (sp + 56) items array 4 (reader 20) 20 :=
  run.storeFrom cont .original size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
