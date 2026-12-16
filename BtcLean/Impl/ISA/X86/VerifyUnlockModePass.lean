import BtcLean.Impl.ISA.X86.VerifyUnlockScanPass
import BtcLean.Impl.ISA.X86.VerifyUnlockModePort

/-!
  # Script scans with a distinct effective input index

  The saved row offset uses the original index. The register binding uses
  the effective loop index, even when ANYONECANPAY isolates a later input.

  Checked claims:
  * The complete scan returns the exact span and preserves both indices.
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

variable {method : UInt8}

/-- A scan from the checked setup through the last GetScriptOp return. -/
structure ModePass (counting : Bool) (i j n : Nat) (s out : State) : Prop where
  /-- The setup reaches this pass with the original cursor and slots. -/
  path : ∃ arm, CheckedTrace permissions s arm ∧
    arm.pc = coreAMD64SignatureHashBase + scanHead counting ∧
    arm.mem = scanLocal s.mem counting ∧ ScanPass j counting n arm out
  /-- The first pass joins at the length call and the second at the data call. -/
  pc : out.pc = coreAMD64SignatureHashBase + scanDone counting
  /-- Both preserved reference registers still identify the local slots. -/
  refs : out.regs 5 = hashSP + 156 ∧ out.regs 12 = hashSP + 168
  /-- The first pass has computed that no separators must be removed. -/
  count : counting = true → out.regs 2 = 0
  /-- The original pointer and exhausted iterator delimit the whole script. -/
  span : readLE out.mem (hashSP + 8) 8 = scriptCode ∧ readLE out.mem (hashSP + 168) 8 = lockAt n
  /-- The selected input's sequence still uses the correct record offset. -/
  offset : readLE out.mem (hashSP + 16) 8 = word (104 * i)

/-- The reached setup executes the complete scan and restores the input
loop, preserving its current digest, selection and record offset. -/
theorem ModeCursor.readScript
    (h : ModeCursor method body i coin hash signature j bytes s)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * i))
    (prior : counting = false → readLE s.mem (hashSP + 8) 8 = scriptCode)
    (run : CheckedTrace permissions s y)
    (site : y.pc = coreAMD64SignatureHashBase + scanHead counting)
    (fs : y.fsBase = s.fsBase) (mem : y.mem = scanLocal s.mem counting)
    (regs : ScanRegs y.regs hashSP scriptCode transaction writerContext (word j) counting)
    (count : counting = true → y.regs 0 = word (Spend.keyHashCode hash signature).length) :
    ∃ out, ModePass counting i j (Spend.keyHashCode hash signature).length s out ∧
      ModeCursor method body i coin hash signature j bytes out := by
  have effects := scanLocal_frame s.mem counting
  have saved := scanLocal_saved s.mem counting prior
  rw [← mem] at effects saved
  obtain ⟨frame, localChange, slot, cursor⟩ := effects
  obtain ⟨_, _, _, _, _, tls, df⟩ := h.regs
  have ready : IndexedScan body i j coin hash signature counting 0 y :=
    ⟨h.source.after frame.span, site, regs, fs.trans tls, Nat.zero_le _, cursor, count, saved.2⟩
  obtain ⟨out, pass⟩ := ready.complete
  obtain ⟨top, bp, it, idx, txPtr, bx, r13⟩ := pass.regs
  have written : Scan.Framed s.mem out.mem (hashSP - 96) 272 :=
    fun a k gap => (pass.frame.below a k gap).trans (localChange a k gap)
  exact ⟨out, ⟨⟨y, run, site, mem, pass⟩, pass.site, ⟨bp, it⟩, pass.count,
      ⟨pass.frame.slots.1.trans saved.1, pass.cursor⟩,
      pass.frame.slots.2.1.trans (slot.trans offset)⟩,
    h.after (frame.trans pass.frame.loopFrame)
      ⟨top, txPtr, idx, bx, r13, pass.tls.trans (fs.trans tls),
        pass.path.direction.trans (run.direction.trans df)⟩
      (h.stream.after written (separate (by decide) (by decide) (by decide)))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
