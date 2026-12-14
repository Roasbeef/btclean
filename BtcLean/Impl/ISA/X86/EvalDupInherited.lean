import BtcLean.Impl.ISA.X86.EvalDupHandler

/-!
  # The inherited OP_DUP source after x86-64 dispatch

  The unlocking script has returned one full slot. Preserve its
  allocation and payload across the new script's first opcode read.

  Checked claims:
  * Dispatch leaves the full stack and runtime resources available
    for the checked duplication handler.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

open Payload (Inputs Appended)
open Payload.Split (Prior)
open StackItems (withItems)

private theorem allocationRead
    (env : Inputs p live m r base sp low fs err canary data 1)
    (prior : Prior p live m r low err old 1 [(buf, bytes)])
    (after : AfterRead r m heap sp err)
    (alloc : DataAllocation live p a n) (i j : Nat) (fits : i + j ≤ n) :
    readLE heap (a + word i) j = readLE m (a + word i) j := by
  have body : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  have recGap := (alloc.apart prior.record).flip
  exact Numeric.fieldAfterRead after
    (Numeric.childGap env.copy.depth (alloc.apart prior.scratch).flip)
    ⟨(alloc.apart body).flip, recGap.storeField 36 4 (by decide),
      recGap.storeField 33 1 (by decide),
      fun nz => (alloc.apart (env.reserved.status nz).1).flip⟩ i j fits

/-- The actual interpreter prefix keeps the previous slot and every
source byte, including across the new script's status writes. -/
theorem source
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop [0x76])
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data 1)
    (prior : Prior p live m r low err old 1 [(buf, bytes)])
    (bound : bytes.length ≤ 520)
    (run : CheckedTrace p ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ s)
    (entered : Entered p m r (bias + coreAMD64EvalScriptBase) sp fs err ret stop s) :
    Source p (withItems live [(buf, bytes)]) s.mem bias sp low fs canary (r 7) old buf bytes ∧
      DisjointRead (r 7) 24 buf bytes.length := by
  obtain ⟨_, _, _, frame, after, _, _, arg, _⟩ := entered
  have key := (after _ _ (Numeric.childGap env.copy.depth env.copy.key.2.2.2.1) frame.safe).trans
    (pending_read m prog.caller.2.2.1)
  have next : Inputs p (withItems live [(buf, bytes)]) s.mem r (bias + coreAMD64EvalScriptBase)
      sp low fs err canary data 1 :=
    (env.after run key).extend fun _ h => .inl h
  have data := prior.stored.2.1.fresh (by simp : (buf, bytes) ∈ [(buf, bytes)])
  have region : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  have above : DisjointRead sp 1848 (r 7) 24 :=
    fun i hi => le_trans (by decide : 1848 ≤ 1856) (env.reserved.away.flip i hi)
  refine ⟨⟨frame.image, frame.exec, next.reserved.image, next.copy, ?_,
    ⟨prog.access, prog.write, next.reserved.frame, next.reserved.away, frame.safe⟩,
    prog.aligned, arg, prior.head.after ?_, prior.stored.2.2, by decide,
    ⟨prior.stored.1.head.1.after ?_, ?_⟩, ⟨prior.stored.2.1.head.1, bound⟩,
    ⟨data.1.2.1, prior.stored.2.1.span (by simp), (data.apart env.copy.frame).flip,
      (data.apart region).flip⟩⟩, (data.apart env.copy.output.1).flip⟩
  · rw [show bias + coreAMD64SizedDeleteBase =
        GetOp.deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) by
      simp only [GetOp.deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact next.release
  · intro i hi
    exact Numeric.fieldAfterRead after (Numeric.childGap env.copy.depth env.copy.output.2.2.2)
      ⟨above, prior.outside⟩ i 8 hi
  · intro i hi
    exact allocationRead env prior after (StackItems.restrictFresh prior.stored.2.2
      (fun _ h => .inl h)) i 8 hi
  intro i hi
  have same := allocationRead env prior after data i 1 (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  have eq : s.mem (buf + word i) = m (buf + word i) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  exact eq.trans (prior.stored.1.head.2 i hi)

end BtcLean.Impl.ISA.X86.Eval.Dup
