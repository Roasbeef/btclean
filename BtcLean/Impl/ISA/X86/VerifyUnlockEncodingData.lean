import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingBoth

/-!
  # Live inputs after the two encoding tests

  Only the checker address has been established so far. Its
  object contents and all signature verification behavior are
  outside this prefix. The checker will receive the original
  vectors and the newly computed script code.

  Checked claims:
  * Both input allocations survive with their original payloads.
  * The script equals FindAndDelete on the complete signature push.
  * The saved checker pointer, version and initialized output remain.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original script stack still owns the two vectors and the
full array at the return from the public-key encoding test. -/
theorem BothChecks.stack
    (h : BothChecks hash signature key ptr address array buffer v u last out first result) :
    MainStack permissions live result.mem sp array 4 [(ptr, signature), (address, key)] := by
  obtain ⟨_, _, _, prior⟩ := h.prior
  obtain ⟨_, _, _, sig, _, pub, _⟩ := h.path
  have changes : Scan.Framed first.mem result.mem findSP 192 :=
    fun a n gap => (pub.reads a n gap).trans (sig.reads a n gap)
  apply prior.stack.after
  · apply prior.stack.header.after
    intro i hi
    exact changes _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findSP 192 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact changes _ _ (away _ _ (held (by decide)))

/-- The script code remains inline and contains exactly the
independently computed deletion result at +685. -/
theorem BothChecks.script
    (h : BothChecks hash signature key ptr address array buffer v u last out first result)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    let code := findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)
    Core.Storage result.mem scriptCode scriptCode code.length ∧
      Core.ScriptRange result.mem scriptCode (scriptCode + word code.length) code := by
  obtain ⟨_, _, _, prior⟩ := h.prior
  have ret := prior.returned.result
  have low : DisjointRead findScratch 288 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  have spill : DisjointRead (helperSP + 8) 4 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  dsimp only
  constructor
  · unfold Core.Storage
    rw [h.reads (scriptCode + 28) 4 (low.field 28 4 (by decide))
        (spill.field 28 4 (by decide)),
      h.reads scriptCode 8 (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact ret.storage
  apply ret.script.after
  intro i hi
  rw [Spend.keyHashDeletion_length size limit] at hi
  have byte := h.reads _ _ (low.field i 1 (by omega)) (spill.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at byte
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) byte

/-- The caller's saved checker pointer, base version and untouched
initial output byte survive the deletion and both checks. -/
theorem BothChecks.inputs
    (h : BothChecks hash signature key ptr address array buffer v u last out first result) :
    readLE result.mem helperSP 8 = 0x4800 ∧ readLE result.mem (helperSP + 44) 4 = 0 ∧
      readLE result.mem (sp + 178) 1 = 1 := by
  obtain ⟨_, _, _, prior⟩ := h.prior
  obtain ⟨_, _, _, built⟩ := prior.returned.scan.start.1
  have after := h.reads
  have before := prior.returned.writes
  unfold EncodingReads at after
  unfold FindWrites at before
  simp (disch := first | apply separate <;> decide | fail) only [after, before]
  exact ⟨built.pushed.mode.1, built.pushed.mode.2, built.pushed.initial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
