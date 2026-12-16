import BtcLean.Impl.ISA.X86.VerifyUnlockSigFields

/-!
  # Advancing to OP_CHECKSIG after a matching EQUALVERIFY

  The third charged operation finished with the opcode position
  still unchanged. The next byte is strictly before the script end.

  Checked claims:
  * `PassedEqual.advance` executes the increment and reaches the reader.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The incremented state has the original two payloads and a reader
with zero current length and twenty bytes of capacity. -/
structure SigLoop (hash : List UInt8) (array : Word) (items : Items)
    (checked t : State) : Prop where
  /-- The comparison finished on the ordinary path. -/
  trace : CheckedTrace permissions checked t
  /-- The linked token reader caller is next. -/
  pc : t.pc = coreAMD64EvalScriptBase + 490
  /-- The increment is the only write. -/
  mem : t.mem = Eval.increment checked.mem sp
  /-- The thread segment is unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The interpreter's active registers are intact. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- The interpreter image remains present. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript t.mem
  /-- The original locking input remains present. -/
  source : Source hash t.mem
  /-- The word references and control flags survived. -/
  fields : SigFields t.mem
  /-- The operation count is unchanged. -/
  ops : (readLE t.mem (sp + 100#64) 4).truncate 32 = 3
  /-- The byte cursor identifies the last script byte. -/
  iter : readLE t.mem (sp + 184#64) 8 = data + 24
  /-- The remaining byte is OP_CHECKSIG. -/
  rest : Core.ScriptRange t.mem (data + 24) (data + 25) [172]
  /-- The temporary vector is still empty. -/
  header : Core.Output.Header t.mem (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20)
  /-- The two original entries still occupy the first two slots. -/
  stack : MainStack permissions live t.mem sp array 4 items
  /-- The retained temporary allocation is separate from every live allocation. -/
  space : DataAllocation (occupied live array 4 items) permissions (reader 20) 20

/-- The comparison ends before the last locking-script opcode, so the
actual interpreter loop proceeds to +490 and increments the position. -/
theorem PassedEqual.advance (h : PassedEqual hash signature key array ptr address v u checked)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20) :
    ∃ t, SigLoop hash array [(ptr, signature), (address, key)] checked t := by
  obtain ⟨source, image, _, _⟩ := handler.loaded size h.reads
  have fields := h.fields handler
  have code := region_mapped image 0 2048
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code run
  have path := Eval.advance (f := checked.flags) (fs := checked.fsBase) code h.regs.2.1
    (readable (by decide)) (writable (by decide) (by decide)) (by decide) run
  rw [← h.pc] at path
  obtain ⟨_, t, trace, pc, mem, tls, liveRegs⟩ := path
  rw [h.iter, fields.last, ite_eq_left (by decide)] at pc
  have keep : SigReads checked.mem t.mem := by rw [mem]; exact .increment _
  refine ⟨t, trace, pc, mem, tls.trans h.tls, ⟨(liveRegs 4 (by decide)).trans h.regs.1,
    (liveRegs 5 (by decide)).trans h.regs.2.1, (liveRegs 12 (by decide)).trans h.regs.2.2⟩,
    Eval.preserve trace image ex, keep.source source, fields.after keep, ?_, ?_, ?_, ?_, ?_,
    h.space⟩
  all_goals rw [mem]
  · simp (disch := decide) only [Eval.increment, DisjointRead.read_field, h.count]
  · simp (disch := decide) only [Eval.increment, DisjointRead.read_field, h.iter]
  · have gap : DisjointRead (sp + 108#64) 4 (data + 24) 1 :=
      separate (by decide) (by decide) (by decide)
    apply h.rest.after
    intro i hi
    have eq := (gap.field i 1 hi).read_store checked.mem (readLE checked.mem (sp + 108#64) 4 + 1)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [Eval.increment, word, BitVec.zeroExtend, BitVec.truncate] using
      congrArg (BitVec.truncate 8) eq
  · have gap : DisjointRead (sp + 108#64) 4 (sp + 288#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact h.readerAt.after fun i hi => (gap.field i 8 hi).read_store _ _
  have gap : DisjointRead (sp + 108#64) 4 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  exact h.stack.after (h.stack.header.after fun i hi => (gap.field i 8 hi).read_store _ _)
    (fun _ _ outside => (outside _ _ (held (by decide))).read_store _ _)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
