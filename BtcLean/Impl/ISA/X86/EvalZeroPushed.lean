import BtcLean.Impl.ISA.X86.EvalZeroInsert
import BtcLean.Impl.ISA.X86.EvalInitialPushed
import BtcLean.Impl.ISA.Spend.ZeroSignaturePush

/-!
  # A zero-length signature and a nonempty key in x86-64 EvalScript

  The first reader consumes the encoded width of the signature push.
  Its remaining suffix supplies the second reader's exact input. The
  first occupied header is null, so only the key needs payload storage.

  Checked claims:
  * OP_0 and each explicit zero length reach the same checked key insertion path.
  * The caller receives the original key above the null signature with two indices used.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open Sequence
open Verify.SequencePool (permissions live Supply)
open Core.SequencePool (headers payload)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {m : Memory} {f : Flags} {r : Nat → Word} {err canary ret data stop : Word}
  {op : UInt8} {program : List UInt8} {token : Script.Token}

/-- The linked interpreter returns a null signature below the complete
key and advances the allocation index to two for every empty push encoding. -/
theorem returns_zeroSignature
    (prog : Program permissions m coreAMD64EvalScriptBase sp 0x6000 err canary ret
      r data stop program)
    (env : Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000 err
      canary data program.length)
    (empty : Output.Header m (r 7) 0 0 0)
    (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (off : (r 2).truncate 32 &&& 64 = 0)
    (init : Supply m 0)
    (seq : Spend.ZeroSignaturePush program op token) :
    ∃ back, KeyPath token.data ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩ back ∧
      Supply back.mem 2 ∧
      Returns permissions back (Published permissions live r sp low 0x6000 err ret
        (headers 2) 2 [(0, []), (payload 1, token.data)] m) := by
  have small := seq.length.trans (by decide : 530 ≤ 10000)
  obtain ⟨tail, suffix, rfl, push, readZero, key⟩ := seq
  obtain ⟨keyOp, keyTail, rfl⟩ := List.exists_cons_of_ne_nil
    (show suffix ≠ [] from fun none => by cases key.nil_iff.mp none)
  obtain ⟨_, rest, _, eq, parse, pos, bound, later⟩ := key.read
  cases eq
  obtain rfl := later.nil_iff.mpr rfl
  have whole : Suffix data (op :: tail) data (op :: tail) :=
    ⟨0, (BitVec.add_zero _).symm, Nat.zero_add _, rfl⟩
  have remaining := whole.drop readZero
  obtain ⟨array, first, called, ready, exit⟩ :=
    beginZeroPush (f := f) prog env empty apart small off push readZero (initialArray _)
  obtain ⟨rfl, next⟩ :=
    firstAddress (s := ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩) (t := first) init called
  obtain ⟨_, view, _⟩ := remaining.ready ready.frame prog env object
  obtain ⟨loop, advance, point⟩ := ready.advance env prog view.live
  obtain ⟨buf, read, via, copied⟩ := point.readKey prog env object
    (Verify.SequencePool.held (by decide)) remaining parse pos bound (keyReader _)
  obtain ⟨rfl, after⟩ := (next.path advance).reader bound via
  have work := copied.frame.inputs prog env (offset := 0) (k := 0) (Nat.zero_le _)
  rw [show data + Tokenizer.word 0 = data from BitVec.add_zero _] at work
  obtain ⟨fresh, ptr, pushed, last, grow, checked, done⟩ :=
    copied.grow (bias := 0) prog work parse ⟨pos, bound⟩ (keyInsert (s := read) after bound)
  obtain ⟨rfl, rfl, inserted⟩ := secondAddress (s := read) after grow
  have consumed := done.iter.trans ((remaining.drop parse).done prog.view)
  obtain ⟨back, deleted, returned⟩ :=
    Initial.finish env prog.ready.text exit done.frame done.stored done.reader.1 done.pc
      done.tls done.regs consumed (Verify.SequencePool.readerRelease _ _)
  have ⟨call, ⟨release, pc, _⟩, reply, _⟩ := deleted
  exact ⟨back, ⟨first, loop, read, pushed, last, called, ready.pc, advance, point.pc,
    via, copied.pc, grow, checked, done.pc, deleted⟩,
    ((inserted.path checked).path release).delete (s := call) pc reply, returned⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
