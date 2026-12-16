import BtcLean.Impl.ISA.X86.EvalLegacyScanCall
import BtcLean.Impl.ISA.X86.VerifyUnlockScanFrame

/-!
  # Separate selected and effective indices for script scans

  The scan tracks a specific suffix at the machine's iterator slot.
  The checker addresses the original input at i. The loop carries j in R14,
  which can differ from i under ANYONECANPAY.

  Checked claims:
  * The original source still supplies the reader entry and access
    checks after the call pushes its return address.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

/-- The reached reader loop with the current suffix and the original
registers and memory needed by its caller. -/
structure IndexedScan (body : TxBody) (i j : Nat) (coin : Coin) (hash signature : List UInt8)
    (counting : Bool) (pos : Nat) (s : State) : Prop where
  /-- The script, code images and original caller remain available. -/
  source : InputSource body i coin hash signature s.mem
  /-- Execution is at the head of the correct scan. -/
  site : s.pc = coreAMD64SignatureHashBase + scanHead counting
  /-- The reference addresses and saved nonvolatile values are exact. -/
  regs : ScanRegs s.regs hashSP scriptCode transaction writerContext (word j) counting
  /-- The thread guard remains addressable. -/
  tls : s.fsBase = 0x6000
  /-- The current suffix may be empty. -/
  bound : pos ≤ (Spend.keyHashCode hash signature).length
  /-- The reader receives the actual iterator stored by its predecessor. -/
  cursor : readLE s.mem (hashSP + 168) 8 = lockAt pos
  /-- The counting loop has already read the size in EAX. -/
  size : counting = true → s.regs 0 = word (Spend.keyHashCode hash signature).length
  /-- The counting loop kept the writer in the local slot. -/
  spill : counting = true → readLE s.mem (hashSP + 56) 8 = writerContext

/-- After the caller pushes its return address both the reader entry
and its access evidence refer to the same suffix of the original script. -/
theorem IndexedScan.entry (h : IndexedScan body i j coin hash signature counting pos s)
    (mem : call.mem = storeLE 8 s.mem (hashSP - 8)
      (coreAMD64SignatureHashBase + scanLink counting)) :
    let code := Spend.keyHashCode hash signature
    scanArea.Entry 88 coreAMD64GetOpBase coreAMD64GetOp call.mem (lockAt pos)
      (scriptCode + word code.length) (code.drop pos) ∧
    UserSpan permissions.readable scanArea.sp 96 ∧
    UserSpan permissions.writable scanArea.sp 88 ∧
    GetOp.ParseAccess permissions scanArea (lockAt pos) (code.drop pos).length := by
  intro code
  have frame : Scan.Framed s.mem call.mem (scratchAt compactLink) 4896 := by
    intro a k gap
    rw [mem]
    exact (gap.storeField 4160 8 (by decide)).read_store _ _
  have current := h.source.after frame
  refine ⟨current.scanEntry h.bound ?_, scanAccess ?_⟩
  · rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)), h.cursor]
  have len : code.length = 4 ∨ code.length = 25 := h.source.inlineCode.2.1
  have bound : pos ≤ code.length := h.bound
  rw [List.length_drop]
  omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
