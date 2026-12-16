import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanBranch
import BtcLean.Impl.ISA.X86.EvalPayloadExcessRelease

/-!
  # The x86-64 EQUALVERIFY mismatch releases its reader

  Reporting error 11 and the pushed return link are the only
  stores. The null alternate stack skips its destructor. The
  reader has zero logical length but retains all twenty bytes
  of capacity.

  Checked claims:
  * The checked mismatch reaches sized delete with the actual
    reader pointer and capacity, then returns to +1438.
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

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Eval.Payload.Sequence (occupied)
variable {t : State}

/-- The error store and pushed link precede the guard check. -/
def failedMemory (m : Memory) : Memory :=
  storeLE 8 (storeLE 4 m (registers 9) 11) (sp - 8) (coreAMD64EvalScriptBase + 1438)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The mismatch arm deletes the allocated reader at capacity.
The actual responder returns to the guard check with R14 zero. -/
theorem BooleanResult.release
    (h : BooleanResult hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20)
    (wrong : Hash160.hash160 key ≠ hash) :
    ∃ back, Eval.Payload.ViaDelete permissions
        (occupied live array 4 [(ptr, signature), (address, key)]) respond
        coreAMD64EvalScriptBase sp (reader 20) 20 t back ∧
      back.pc = coreAMD64EvalScriptBase + 1438 ∧ back.fsBase = 0x6000 ∧
      back.regs 5 = sp + 1840 ∧ back.regs 14 = 0 ∧ back.mem = failedMemory t.mem := by
  obtain ⟨mark, path, site, tls, top, bp, first, no, last, mem⟩ := h.mismatch handler wrong
  obtain ⟨_, image, del, _⟩ := handler.loaded size h.reads
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have loaded := region_mapped (Eval.preserve path image ex) 0 2048
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at loaded run
  have field (off : Word) (fit : off.toNat + 8 ≤ 1856) :
      readLE mark.mem (sp + off) 8 = readLE v.mem (sp + off) 8 := by
    have gap : DisjointRead (registers 9) 4 sp 1856 :=
      separate (by decide) (by decide) (by decide)
    have kept := gap.field off.toNat 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at kept
    rw [mem, kept.read_store, h.reads.2 _ _ fit]
  have limit := handler.empty.2.2
  rw [BitVec.add_assoc] at limit
  have call := Eval.Payload.Excess.call (f := mark.flags) (fs := mark.fsBase) (n := 20)
    loaded (readable (by decide)) (writable (by decide) (by decide)) top bp first last no
    ((field _ (by decide)).trans handler.empty.1) ((field 304 (by decide)).trans limit)
    (by decide) (by decide) run
  rw [← site] at call
  obtain ⟨_, req, trace, pc, fs, stack, saved, value, arg, len, effect⟩ := call
  have link : readLE req.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 1438 := by
    rw [effect, Scan.read_eight]
  have reached : req.pc = coreAMD64SizedDeleteBase := pc
  have route := path.trans trace
  have dx : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  let keep := occupied live array 4 [(ptr, signature), (address, key)]
  have abi := VerifyWitness.resume_abi keep req 0
  refine ⟨VerifyWitness.resume req 0, ⟨req, ⟨route, pc, ?_, ?_, stack, by decide,
      readable (by decide), link, by decide, arg, by decide, len⟩, deleteAt reached, abi⟩,
    ?_, fs.trans tls, (abi.2.2.2.1 5 (by decide)).trans saved,
    (abi.2.2.2.1 14 (by decide)).trans value, ?_⟩
  · rw [reached]
    exact Eval.preserve route del dx
  · rw [reached]
    exact dx
  · rw [abi.1, stack, link]
  change req.mem = _
  rw [effect, mem]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
