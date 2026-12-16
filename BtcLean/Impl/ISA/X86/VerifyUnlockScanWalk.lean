import BtcLean.Impl.ISA.X86.VerifyUnlockScanStep
import BtcLean.Impl.ISA.X86.VerifyUnlockScanFinish

/-!
  # The two finite script traversals

  A whole-token parse with no separators determines how many
  successful linked calls precede the final empty-suffix call.

  Checked claims:
  * Either loop executes to its own join point on the original
    processed program. Payload bytes never count as opcodes.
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

/-- Each nonseparator read and its branch can be prepended to the
remaining trace while preserving all postconditions. -/
theorem ScanPass.prepend (pass : ScanPass i counting n y out) (path : CheckedTrace permissions s y)
    (frame : ScanFrame s.mem y.mem) (tls : y.fsBase = s.fsBase) :
    ScanPass i counting n s out :=
  ⟨path.trans pass.path, pass.site, pass.tls.trans tls, pass.regs, frame.trans pass.frame,
    pass.cursor, pass.count⟩

/-- A complete separator-free parse yields a checked traversal of this
suffix all the way to the exhausted reader call and its exit. -/
theorem IndexedScan.walk (h : IndexedScan body i j coin hash signature counting pos s)
    (tokens : Spend.SeparatorFree (Spend.keyHashCode hash signature) pos) :
    ∃ out, ScanPass j counting (Spend.keyHashCode hash signature).length s out := by
  obtain ⟨steps⟩ := tokens
  induction steps generalizing s with
  | done => exact h.finish (h.read (fun {_} mem => h.entry mem))
  | next lt read skip _ ih =>
    obtain ⟨y, path, frame, tls, again⟩ :=
      h.step (h.read (fun {_} mem => h.entry mem)) lt read skip
    obtain ⟨out, tail⟩ := ih again
    exact ⟨out, tail.prepend path frame tls⟩

/-- Both passes over the initial P2PKH script run to completion,
including the case where FindAndDelete removed the hash push. -/
theorem IndexedScan.complete (h : IndexedScan body i j coin hash signature counting 0 s) :
    ∃ out, ScanPass j counting (Spend.keyHashCode hash signature).length s out :=
  h.walk h.source.inlineCode.2.2

/-- A complete separator-free parse yields a checked traversal of this
suffix all the way to the exhausted reader call and its exit. -/
theorem ScanAt.walk (h : ScanAt body i coin hash signature counting pos s)
    (tokens : Spend.SeparatorFree (Spend.keyHashCode hash signature) pos) :
    ∃ out, ScanPass i counting (Spend.keyHashCode hash signature).length s out := by
  obtain ⟨steps⟩ := tokens
  induction steps generalizing s with
  | done => exact h.finish
  | next lt read skip _ ih =>
    obtain ⟨y, path, frame, tls, again⟩ := h.step lt read skip
    obtain ⟨out, tail⟩ := ih again
    exact ⟨out, tail.prepend path frame tls⟩

/-- Both passes over the initial P2PKH script run to completion,
including the case where FindAndDelete removed the hash push. -/
theorem ScanAt.complete (h : ScanAt body i coin hash signature counting 0 s) :
    ∃ out, ScanPass i counting (Spend.keyHashCode hash signature).length s out :=
  h.walk h.source.inlineCode.2.2

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
