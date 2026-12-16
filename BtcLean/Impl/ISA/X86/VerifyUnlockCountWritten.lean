import BtcLean.Impl.ISA.X86.VerifyUnlockCountCall

/-!
  # The complete input count in the legacy signing stream

  The earlier four-byte write and the selected CompactSize arm use
  the same receiver. Its exact byte stream equals the independent
  preimage through the input count.

  Checked claims:
  * The executed helper returns to SignatureHash +2130 with the exact
    count in RBP and the preceding version and wire count buffered.
  * The actual stream is an initial segment of the independent preimage.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open Core.Legacy (inputPrefix)
open Eval.LegacyHash (allCountFrame)

variable {first second : Memory}

/-- The count call and terminal return at the current transaction's
input length, starting with the reached version prefix. -/
structure CountWritten (tx : Tx) (i : Nat) (hash signature : List UInt8)
    (s start out : State) (first second : Memory) : Prop where
  /-- SignatureHash computes the count from its actual input vector. -/
  request : CountCall s start tx.body.inputs.val.length i
  /-- The reached helper writes that count and returns to the caller. -/
  run : CompactRun start out tx.body.inputs.val.length
    (versionPrefix tx i hash signature) first second

/-- Any admitted version response and any subsequent scratch memories
give a linked return from the CompactSize input-count writer. -/
theorem VersionWritten.writeCount
    (h : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (first second : Memory) :
    ∃ start out, CountWritten tx i hash signature s start out first second := by
  obtain ⟨start, request, entry⟩ := h.countCall limits selected size bound
  obtain ⟨out, run⟩ := entry.run first second
  exact ⟨start, out, request, run⟩

/-- The actual return restores the count in RBP and the writer pointer
in R13. The reached context buffers the entire independent prefix. -/
theorem CountWritten.result (h : CountWritten tx i hash signature s start out first second) :
    out.pc = coreAMD64SignatureHashBase + 2130 ∧ out.regs 4 = hashSP ∧
    out.regs 5 = word tx.body.inputs.val.length ∧ out.regs 13 = writerContext ∧
    out.regs 14 = word i ∧ out.regs 15 = transaction ∧ out.regs 3 = scriptCode ∧
    out.fsBase = 0x6000 ∧ out.directionFlag = false ∧
    Core.Sha.Buffered out.mem writerContext (inputPrefix tx.body 1) := by
  obtain ⟨_, done⟩ := h.run.exit
  obtain ⟨bp, index, body, bx, ctx⟩ := h.request.kept
  obtain ⟨rbx, rbp, _, r13, r14, r15⟩ := done.kept
  refine ⟨?_, done.caller.2, rbp.trans bp, r13.trans ctx, r14.trans index,
    r15.trans body, rbx.trans bx, done.thread.1, done.thread.2, ?_⟩
  · have resume : out.pc = readLE start.mem writerLink 8 := done.caller.1
    rw [resume, h.request.mem, allCountFrame, writerLink, Scan.read_eight]
  have data := done.data
  rw [versionPrefix, Core.Legacy.version_prefix] at data
  rw [Core.Legacy.inputPrefix_all]
  exact data

/-- For any selected input the reached SHA state contains the exact
prefix of the Script signing preimage, with its measured byte count. -/
theorem CountWritten.preimage (h : CountWritten tx i hash signature s start out first second)
    (valid : i < tx.body.inputs.val.length) :
    readLE out.mem (writerContext + 96) 8 = word (inputPrefix tx.body 1).length ∧
    Core.Sha.Buffered out.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) tx.body i 1).take
        (inputPrefix tx.body 1).length) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h.result
  rw [Core.Legacy.inputPrefix_take valid]
  exact ⟨data.count, data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
