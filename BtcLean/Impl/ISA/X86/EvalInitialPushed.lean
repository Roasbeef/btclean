import BtcLean.Impl.ISA.X86.EvalInitialPool

/-!
  # The linked x86-64 unlocking interpreter on OP_0 and a key

  The two physical headers correspond to the original pushes. Only
  the nonempty key needs reader and payload storage. The full stack
  survives the actual reader delete and interpreter return.

  Checked claims:
  * Four consecutive call sequences reach the reader's release with both slots occupied.
  * The null signature and given key return with the original caller link and frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence
open Verify.SequencePool (permissions live respond Supply lower access move give)
open Core.SequencePool (Earlier reader headers payload)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}


/-- A one-header reservation, key read, growth and reader release use
the checked traces and concrete replies from this same interpreter. -/
def KeyPath (key : List UInt8) (s back : State) : Prop :=
  let base := coreAMD64EvalScriptBase
  let n := key.length
  let buf := reader n
  let items : Items := [(0, []), (payload 1, key)]
  ∃ first loop read pushed last,
    Eval.Copy.Via permissions live reserve (base + 1094) low (headers 1) s first ∧
    first.pc = base + 723 ∧ CheckedTrace permissions first loop ∧ loop.pc = base + 490 ∧
    Allocated permissions (withRegion live (headers 1) 24)
      respond base sp low buf n loop read ∧ read.pc = base + 533 ∧
    FullVia permissions (inserting live buf n [(0, [])]) respond
      0 move sp low 0x6000 (s.regs 7) (headers 1) (headers 2) buf (payload 1) 1 n read pushed ∧
    CheckedTrace permissions pushed last ∧ last.pc = base + 723 ∧
    ViaDelete permissions (Sequence.protect live low (headers 2) 2 items)
      respond base sp buf n last back

/-- The actual pair of pushes returns the null signature below the complete
key and leaves the next allocation index at two. -/
theorem returns_emptySignature
    (prog : Program permissions m coreAMD64EvalScriptBase sp 0x6000 err canary ret
      r data stop program)
    (env : Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000 err
      canary data program.length)
    (empty : Output.Header m (r 7) 0 0 0)
    (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (off : (r 2).truncate 32 &&& 64 = 0)
    (init : Supply m 0)
    (seq : Spend.EmptySignaturePush program token) :
    ∃ back, KeyPath token.data ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩ back ∧
      Supply back.mem 2 ∧
      Returns permissions back (Published permissions live r sp low 0x6000 err ret
        (headers 2) 2 [(0, []), (payload 1, token.data)] m) := by
  have small := seq.length.trans (by decide : 526 ≤ 10000)
  obtain ⟨suffix, rfl, key⟩ := seq
  obtain ⟨op, tail, rfl⟩ := List.exists_cons_of_ne_nil
    (show suffix ≠ [] from fun none => by cases key.nil_iff.mp none)
  obtain ⟨_, rest, _, eq, parse, pos, bound, later⟩ := key.read
  cases eq
  obtain rfl := later.nil_iff.mpr rfl
  have remaining : Suffix data (0 :: op :: tail) (data + 1) (op :: tail) :=
    ⟨1, rfl, by simp [Nat.add_comm], rfl⟩
  obtain ⟨array, first, called, ready, exit⟩ :=
    beginZero (f := f) prog env empty apart small off (initialArray _)
  obtain ⟨rfl, next⟩ :=
    firstAddress (s := ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩) (t := first) init called
  obtain ⟨_, view, _⟩ := remaining.ready ready.frame prog env object
  obtain ⟨loop, advance, point⟩ := ready.advance env prog view.live
  obtain ⟨buf, read, via, copied⟩ := point.readKey prog env object
    (Verify.SequencePool.held (by decide)) remaining parse pos bound (keyReader _)
  obtain ⟨rfl, after⟩ := (next.path advance).reader bound via
  have work := copied.frame.inputs prog env (offset := 0) (k := 0) (Nat.zero_le _)
  rw [show data + word 0 = data from BitVec.add_zero _] at work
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
