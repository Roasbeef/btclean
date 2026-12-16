import BtcLean.Impl.ISA.X86.VerifyUnlockSigAt

/-!
  # The corresponding x86-64 OP_CHECKSIG entry

  The original two pushes supply the signature and public key.
  The comparison succeeded before the final token was consumed.
  No checker object or signature verification result is assumed here.

  Checked claims:
  * `reachCheckSig` reaches the handler at +3420 with the two original vectors.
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

/-- The linked final read and dispatch preserve the precise call
frame outside the reader, opcode, cursor and two counter writes. -/
theorem SigAt.carry (h : SigAt hash array items next entry target)
    (loop : SigLoop hash array items checked next) :
    CheckedTrace permissions checked target ∧ SigReads checked.mem target.mem := by
  obtain ⟨⟨_, out, run, _, step, eq⟩, _, _, _, keep, _⟩ := h.read.via
  subst out
  have start : SigReads checked.mem next.mem := by rw [loop.mem]; exact .increment _
  have charged : SigReads entry.mem target.mem := by rw [h.mem]; exact .charged _
  exact ⟨loop.trace.trans ((run.tail step).trans h.trace),
    (start.trans (.reader keep)).trans charged⟩

/-- The linked handler has consumed the locking script. Both unlocking
payloads remain present at their original addresses before signature checks. -/
structure AtCheckSig (hash signature key : List UInt8) (array ptr address : Word)
    (v u target : State) : Prop where
  /-- The matching comparison, increment and final read all precede dispatch. -/
  via : ∃ checked next entry,
    PassedEqual hash signature key array ptr address v u checked ∧
    SigLoop hash array [(ptr, signature), (address, key)] checked next ∧
    SigAt hash array [(ptr, signature), (address, key)] next entry target
  /-- This is the real dispatch address for opcode 172. -/
  pc : target.pc = coreAMD64EvalScriptBase + 3420
  /-- The mapped interpreter survives the entire read and charge. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript target.mem
  /-- Both original return frames survive. -/
  caller : Caller target.mem
  /-- The locking input and external fields are unchanged. -/
  source : Source hash target.mem
  /-- The script end, arguments and version remain available. -/
  fields : SigFields target.mem
  /-- The checked path has kept the ABI direction flag clear. -/
  direction : target.directionFlag = false
  /-- The first vector still stores the original signature. -/
  sig : Core.Output.Holds target.mem array ptr (ptr + word signature.length) signature
  /-- The second vector still stores the public key whose hash matched. -/
  pub : Core.Output.Holds target.mem (array + 24) address (address + word key.length) key

/-- If the unlocking public key has the committed hash, every admitted
service execution enters OP_CHECKSIG with the two original payloads.
This claim ends before running the signature handler. -/
theorem reachCheckSig {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ s,
        AtCheckSig hash signature.data key.data array ptr address target u s) := by
  apply (passComparison seq pk size same).extend
  intro array ptr address fresh call result target invoked out u site _
  rintro ⟨checked, pass⟩
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  obtain ⟨next, loop⟩ := pass.advance handler size
  obtain ⟨entry, read⟩ := loop.read size
  obtain ⟨s, arrived⟩ := (read.preserved loop size).dispatch size
  obtain ⟨trace, keep⟩ := arrived.carry loop
  obtain ⟨_, _, _, pop, test⟩ := pass.via
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have df := trace.direction.trans (test.direction.trans pop.direction)
  refine ⟨s, ⟨checked, next, entry, pass, loop, arrived⟩, arrived.pc,
    Eval.preserve arrived.trace arrived.read.image ex, keep.caller pass.caller,
    keep.source (handler.loaded size pass.reads).1, (pass.fields handler).after keep, df, ?_,
    arrived.stack.storage.1 1 (by simp)⟩
  have first := arrived.stack.storage.1 0 (by simp)
  simpa [word] using first

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
