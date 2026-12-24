import BtcLean.Impl.ISA.X86.EvalZeroKeyPool
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceBegin
import BtcLean.Impl.ISA.Spend.ZeroKeyPush

/-!
  # Reading an empty public key after an x86-64 signature push

  The first push allocates the reader, the one-slot array and the
  signature's own copy. The second reader call finds no payload and
  keeps the first buffer at its original capacity.

  Checked claims:
  * The first position update sees exactly the signature bytes.
  * The second read changes neither the stack nor the allocation index.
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

/-- Reader and stack-copy calls of the original program install the
nonempty signature and stop at the first position update. -/
def SignaturePath (bytes : List UInt8) (s t : State) : Prop :=
  let base := coreAMD64EvalScriptBase
  let n := bytes.length
  ∃ entry copied,
    Allocated permissions live respond base sp low (reader n) n s entry ∧
    Insertion permissions live respond base move low (reader n) (headers 1) (payload 0) n
      entry copied ∧ CheckedTrace permissions copied t ∧ t.pc = base + 723

private theorem pool {n : Nat} (init : Supply s.mem 0) (size : n ≤ 520) :
    Allocations permissions live respond coreAMD64EvalScriptBase sp low n s := by
  have clean : (0 : Word) + coreAMD64EvalScriptBase = coreAMD64EvalScriptBase := BitVec.zero_add _
  have h := init.allocations size
  exact clean ▸ h

/-- The first push reaches the common position update with one owned
signature and one issued payload index. -/
theorem signatureFirst {opcode : UInt8} {tail rest : List UInt8} {site : Word}
    (prog : Program permissions m coreAMD64EvalScriptBase sp 0x6000 err canary ret
      r data stop (opcode :: tail))
    (env : Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000 err
      canary data (opcode :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0)
    (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (opcode :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (init : Supply m 0) (area : r 9 = sp + site) (status : site = 2176 ∨ site = 2304)
    (err' : err = 0x4000)
    (parse : Script.Token.read opcode tail = some (signature, rest))
    (pos : 0 < signature.data.length) (bound : signature.data.length ≤ 520) :
    ∃ t heap, SignaturePath signature.data ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩ t ∧
      Supply t.mem 1 ∧ ExitFrame permissions heap coreAMD64EvalScriptBase sp 0x6000 ret err r ∧
      Point permissions live r m low sp 0x6000 err ret stop (headers 1) 1
        [(payload 0, signature.data)] (reader signature.data.length) signature.data.length
        (coreAMD64EvalScriptBase + 723) (data + word signature.byteSize) 0 signature.data t := by
  subst err'
  let start : State := ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩
  obtain ⟨buf, ⟨pc, regs, flags, mem, seg⟩, first, facts, state⟩ :=
    readyWithCounters (f := f) prog env empty apart small off parse pos bound
      (Verify.SequencePool.firstRead _)
  have loc := state.1
  have thread := state.2.1
  dsimp only at loc thread
  subst pc seg
  obtain ⟨_, _, _, _, _, _, dst, _, _, _, _, _, _, _, nulls, alloc, item, inputs, heap, frame,
    exit, kept⟩ := id state
  have fresh : StackCopy.DataAllocation live permissions buf signature.data.length := alloc
  have response := pool (s := start) init bound _ _ first state.1
  obtain ⟨header, bytes⟩ := response fresh
  have lib := Supply.firstLibraryAt (s := start) (r := fun _ => 0x4000)
    (n := signature.data.length) init area status rfl
  have bulk := lib.after (bias := 0) first env frame kept alloc
  obtain ⟨array, ptr, t, calls, slots, storage, filled⟩ :=
    Payload.insert (bias := 0) inputs (dst.symm ▸ nulls) item alloc pos bound header bytes bulk
  obtain ⟨u, trace, point⟩ :=
    firstPoint env prog.ready.text off pos first state facts calls slots storage filled
  obtain ⟨rfl, one⟩ := Supply.reader (s := start) init bound first
  obtain ⟨rfl, rfl, two⟩ := one.first calls
  exact ⟨u, heap, ⟨_, t, first, calls, trace, point.site⟩, two.path trace, exit, point⟩

/-- The second reader call consumes the entire empty token. It keeps
the first buffer and leaves the signature as the only stack item. -/
theorem keyRead
    (point : Point permissions live r m low sp 0x6000 err ret stop (headers 1) 1
      [(payload 0, bytes)] (reader bytes.length) bytes.length (coreAMD64EvalScriptBase + 723)
      (data + word signature.byteSize) 0 bytes s)
    (prog : Program permissions m coreAMD64EvalScriptBase sp 0x6000 err canary ret
      r data stop program)
    (env : Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000 err
      canary data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32) {tail : List UInt8}
    (remaining : Suffix data program (data + word signature.byteSize) (op :: tail))
    (parse : Script.Token.read op tail = some (⟨op, []⟩, [])) :
    ∃ t, CheckedTrace permissions s t ∧
      NullRead permissions live r m coreAMD64EvalScriptBase low sp 0x6000 err ret stop
        (headers 1) (reader bytes.length) bytes.length stop op [(payload 0, bytes)] t := by
  obtain ⟨_, view, _⟩ := remaining.ready point.frame prog env object
  obtain ⟨loop, advance, point⟩ := point.advance env prog le_rfl view.live
  obtain ⟨endAt, script, nextEnv, access', safe⟩ := remaining.ready point.frame prog env object
  obtain ⟨_, call, path, args⟩ := point.invoke prog
    (point.frame.mapped prog.ready.text prog.ready.exec env.reserved.image) endAt script access'
  have none : Core.Output.payload (op :: tail) = [] := by
    rw [Core.Output.payload, Scan.read, parse]
  obtain ⟨dest, t, run, site, seg, regs, keep, yes, opcode, cursor, fresh, vec⟩ :=
    readToken (response := respond) args path (nextEnv.extend (fun _ h => .inl (.inl h)))
      access' script prog.access prog.write safe prog.caller.2.1
      (prog.ready.exec.2 533 (by decide +kernel)).1 point.storage.reader
      (fun large => by simp [none] at large) point.regs parse
  let h : Mark := ⟨s, headers 1, 1, [(payload 0, bytes)], reader bytes.length, bytes.length,
    bytes, data + word signature.byteSize, op :: tail⟩
  have loaded := Sequence.afterRead (h := h) (token := ⟨op, []⟩) point env
    prog.caller.2.1 path run site
    seg regs keep yes opcode cursor fresh vec
  obtain ⟨state, _, code⟩ := loaded
  have buffer : max h.cap (⟨op, []⟩ : Script.Token).data.length = bytes.length := by simp [h]
  rw [buffer] at state
  obtain ⟨before, same, _, last⟩ := run
  rw [ite_eq_left (show (⟨op, []⟩ : Script.Token).data.length ≤ bytes.length from
    Nat.zero_le _)] at same
  obtain ⟨rfl, trace⟩ := same
  have space := state.storage.stored.2.1.withReader state.storage.stored.2.2 state.storage.reader
  have consumed : data + word signature.byteSize + word (⟨op, []⟩ : Script.Token).byteSize = stop :=
    (remaining.drop parse).done prog.view
  exact ⟨t, ((advance.trans path).trans trace).tail last,
    ⟨state.site, state.tls, state.regs, state.frame, state.head,
      ⟨state.storage.stored.1, space.1.backed, space.2.1⟩, state.reader,
      state.iter.trans consumed, state.active, yes, code⟩⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
