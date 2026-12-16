import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerSlot

/-!
  # Loop control after the false signature output

  The interpreter needs a balanced control stack, the original
  status pointer and both reader bounds. The checked signature
  call overwrites only its own spills and result within this frame.

  Checked claims:
  * The version test and control depth survive EQUALVERIFY and CHECKSIG.
  * The end cursor, empty reader and charge count agree with the final read.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable {fresh : Word} {call : State}

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- Both carried words used on successful interpreter exit come from
the real EQUALVERIFY frame, before the final opcode was read. -/
theorem AtCheckSig.exitFields
    (site : AtCheckSig hash signature key array ptr address v u entry)
    (equal : AtEqualVerify hash signature key ptr address array fresh call result v) :
    readLE entry.mem (sp + 66#64) 1 = 1 ∧ (readLE entry.mem (sp + 96#64) 4).truncate 32 = 0 := by
  obtain ⟨_, _, earlier, _, _, handler⟩ := equal.1
  obtain ⟨checked, _, _, pass, loop, arrived⟩ := site.via
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (gap : DisjointRead (sp + 100#64) 4 (sp + off) k)
      (pos : DisjointRead (sp + 108#64) 4 (sp + off) k)
      (op : DisjointRead (sp + 180#64) 4 (sp + off) k)
      (iter : DisjointRead (sp + 184#64) 8 (sp + off) k)
      (head : DisjointRead (sp + 288#64) 24 (sp + off) k) :
      readLE entry.mem (sp + off) k = readLE earlier.mem (sp + off) k := by
    rw [(arrived.carry loop).2.slot _ _ fit gap pos op iter head, pass.reads.2 _ _ fit,
      handler.mem, Eval.charge, gap.read_store]
  simpa (disch := first | decide | exact separate (by decide) (by decide) (by decide))
    only [same] using And.intro handler.read.frame.one handler.read.frame.depth

/-- After the empty result is published, the cursor has reached the
end and the reader still owns the twenty-byte commitment buffer. -/
structure FalseControl (m : Memory) : Prop where
  /-- The interpreter arguments and empty alternate stack survive. -/
  fields : SigFields m
  /-- The version check succeeded. -/
  one : readLE m (sp + 66#64) 1 = 1
  /-- No conditional is left open. -/
  balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0
  /-- Four non-push opcodes were charged. -/
  charge : (readLE m (sp + 100#64) 4).truncate 32 = 4
  /-- The last byte was consumed. -/
  iter : readLE m (sp + 184#64) 8 = data + 25
  /-- The empty buffer retains its original allocation. -/
  buffer : Core.Output.Header m (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20)

/-- Both helper calls and all result writes leave the exit fields
from the reached signature handler available for the final depth test. -/
theorem ConsumedInputs.control
    (h : ConsumedInputs hash signature key ptr address array v u done t copy deep)
    (equal : AtEqualVerify hash signature key ptr address array fresh call result v) :
    FalseControl (falseMemory t.mem array) := by
  obtain ⟨origin, _, bound, keep, _⟩ := h.start.preserved
  obtain ⟨_, _, _, _, _, handler⟩ := bound.start.via
  obtain ⟨one, depth⟩ := bound.start.exitFields equal
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (a : ScratchGap deep (sp + off) k)
      (b : DisjointRead signatureBuffer 784 (sp + off) k)
      (c : DisjointRead (sp + 56) 8 (sp + off) k)
      (d : DisjointRead (sp + 178) 1 (sp + off) k) :
      readLE (falseMemory t.mem array) (sp + off) k = readLE origin.mem (sp + off) k :=
    (h.readAfter.2 _ _ fit).trans (keep.read _ _ (by
      simpa [word] using (held (a := sp) (n := 1856) (by decide)).field off.toNat k fit) a b c d)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals simp (disch := first | decide |
      cases deep <;> exact separate (by decide) (by decide) (by decide))
      only [Eval.References, same]
    exacts [bound.start.fields.refs, bound.start.fields.last, bound.start.fields.active,
      bound.start.fields.version, bound.start.fields.main, bound.start.fields.status,
      bound.start.fields.alt]
  all_goals simp (disch := first | decide |
      cases deep <;> exact separate (by decide) (by decide) (by decide))
    only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd, same]
  exacts [one, depth, handler.count, handler.iter, handler.empty]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
