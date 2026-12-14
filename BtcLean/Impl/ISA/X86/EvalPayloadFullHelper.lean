import BtcLean.Impl.ISA.X86.EvalPayloadFullInputs

/-!
  # The checked x86-64 full-stack call supplies the growth ABI

  The linked CALL pushes its incoming link below the interpreter. The
  old array, guard and complete reader buffer are separate from that
  store and from the helper's 112-byte frame.

  Checked claims:
  * The reached helper has all entry resources for array growth.
  * The reader retains its current capacity and original bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays afterMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs canary stack old array ptr buf a : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n d cap k : Nat}
  {s t u : State} {response : State → Option State}

variable {script : Word}

/-- The copy helper's entry resources and end iterator follow from
the dispatch and the caller's represented stack. -/
theorem FullInputs.helper
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes)
    (same : s.mem = m) (path : CheckedTrace p s t)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack script
      (spareSlot old d) m t) :
    StackCopy.GrowthInputs p live t.mem t.regs bias low fs canary old d := by
  obtain ⟨_, _, top, _, _, dst, last, src, _, state⟩ := call
  have key : readLE t.mem (fs + 40) 8 = readLE s.mem (fs + 40) 8 := by
    rw [same, state, pushLink_read env.caller.key.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, last⟩, env.storage, env.depth⟩
  · rw [top, dst, show low + 128#64 + 8 = sp by rw [env.caller.depth, BitVec.add_assoc]; rfl]
    exact Eval.Copy.Resources.after (same ▸ env.caller) path key
  · rw [state, top, pushLink, Scan.read_eight, BitVec.add_assoc _ 1094 1017]
    exact (env.exec.2 2111 (by decide +kernel)).1
  · exact ⟨env.release.1, Eval.preserve path (same ▸ env.release.2.1) env.release.2.2,
      env.release.2.2⟩
  · rw [src, dst]
    exact ⟨env.frame.2.2.1.field 288 24 (by decide), Spend.xSlot env.frame.1 (by decide),
      ((above env.caller.depth).storeField 16 112 (by decide)).field 288 24 (by decide),
      env.frame.2.2.2.field 288 24 (by decide)⟩
  · rw [state, dst]
    exact env.head.after fun i hi => pushLink_read (env.caller.output.2.2.2.field i 8 hi) _

/-- The reader's three fields and all bytes remain available at the reached CALL. -/
theorem FullInputs.payload
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack script
      (spareSlot old d) m t) :
    Output.Holds t.mem (t.regs 2) buf (buf + word cap) bytes := by
  obtain ⟨_, _, _, _, _, _, _, src, _, state⟩ := call
  rw [src, state]
  refine ⟨env.reader.1.after ?_, ?_⟩
  · exact fun i hi => pushLink_read (((above env.caller.depth).field 288 24 (by decide)).field
      i 8 hi) _
  · intro i hi
    have fits : i + 1 ≤ cap := by have := env.size.2.2; omega
    have apart := env.source.2.2.1.storeField 112 8 (by decide)
    rw [show low + 16 + word 112 = low + 128#64 by rw [BitVec.add_assoc]; rfl] at apart
    have eq := (apart.field i 1 fits).read_store m (spareBase bias + 1017)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    apply Eq.trans _ (env.reader.2 i hi)
    simpa [pushLink, spareBase, word, BitVec.zeroExtend, BitVec.truncate] using
      congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Payload
