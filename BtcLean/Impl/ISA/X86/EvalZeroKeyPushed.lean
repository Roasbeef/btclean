import BtcLean.Impl.ISA.X86.EvalZeroKeyRead

/-!
  # The x86-64 unlocking return for a nonempty signature and an empty key

  The growth helper appends an independent null header behind the
  signature. Interpreter cleanup releases only the original reader.

  Checked claims:
  * The caller receives the signature bytes followed by a null key slot.
  * The reader is released at its original capacity before the return.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackItems (Items withItems withRegion)
open Sequence
open Verify.SequencePool (permissions live respond Supply lower access move give)
open Core.SequencePool (Earlier reader headers payload)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {m : Memory} {f : Flags} {r : Nat → Word} {err canary ret data stop stack array : Word}
  {op firstOp : UInt8} {program bytes : List UInt8} {signature : Script.Token} {cap : Nat}
  {items : Items} {s t : State}

/-- The whole path has one reader allocation, two array allocations and
one payload. The final delete names the buffer of the signature read. -/
def ZeroKeyPath (bytes : List UInt8) (stack : Word) (s back : State) : Prop :=
  let base := coreAMD64EvalScriptBase
  let n := bytes.length
  let items : Items := [(payload 0, bytes)]
  ∃ first read pushed,
    SignaturePath bytes s first ∧ CheckedTrace permissions first read ∧ read.pc = base + 533 ∧
    NullVia permissions (inserting live (reader n) n items) reserveKey 0 sp low 0x6000 stack
      (headers 1) (headers 2) 1 read pushed ∧ pushed.pc = base + 723 ∧
    ViaDelete permissions (protect live low (headers 2) 2 (items ++ [(0, [])])) respond base sp
      (reader n) n pushed back

/-- A nonempty first push and any encoding of the empty second push
return successfully with the signature and null key in script order. -/
theorem returns_zeroKey {site : Word}
    (prog : Program permissions m coreAMD64EvalScriptBase sp 0x6000 err canary ret
      r data stop program)
    (env : Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000 err
      canary data program.length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32) (off : (r 2).truncate 32 &&& 64 = 0)
    (init : Supply m 0) (area : r 9 = sp + site) (status : site = 2176 ∨ site = 2304)
    (err' : err = 0x4000)
    (seq : Spend.ZeroKeyPush program signature op) (pos : 0 < signature.data.length) :
    ∃ back, ZeroKeyPath signature.data (r 7) ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩ back ∧
      Supply back.mem 2 ∧
      Returns permissions back (Published permissions live r sp low 0x6000 err ret
        (headers 2) 2 [(payload 0, signature.data), (0, [])] m) := by
  have small := seq.length.trans (by decide : 530 ≤ 10000)
  obtain ⟨tail, rest, rfl, _, bound, parse, push, last⟩ := seq
  obtain ⟨first, heap, run, one, exit, point⟩ :=
    signatureFirst (f := f) prog env empty apart small off init area status err' parse pos bound
  have whole : Suffix data (signature.opcode :: tail) data (signature.opcode :: tail) :=
    ⟨0, (BitVec.add_zero _).symm, Nat.zero_add _, rfl⟩
  obtain ⟨read, trace, state⟩ := keyRead point prog env object (whole.drop parse) last
  have work := state.frame.inputs prog env (offset := 0) (k := 0) (Nat.zero_le _)
  rw [show data + word 0 = data from BitVec.add_zero _] at work
  have early : Earlier live [(payload 0, signature.data)] :=
    lower.empty.append (by decide) bound
  obtain ⟨array, pushed, grow, done⟩ :=
    state.grow (bias := 0) prog work push (by simp) (keyService rfl early bound read)
  obtain ⟨rfl, two⟩ := keyAddress (one.path trace) grow
  obtain ⟨back, deleted, returned⟩ :=
    done.release env prog.ready.text exit (by simp)
      (StackItems.restrictFresh point.storage.reader fun _ h => .inl (.inl h))
      (Verify.SequencePool.readerRelease _ _)
  have ⟨call, ⟨release, pc, _⟩, reply, _⟩ := deleted
  exact ⟨back, ⟨first, read, pushed, run, trace, state.pc, grow, done.pc, deleted⟩,
    (two.path release).delete (s := call) pc reply, returned⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
