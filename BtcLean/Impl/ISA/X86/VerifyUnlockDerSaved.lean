import BtcLean.Impl.ISA.X86.VerifyUnlockDerEntry
import BtcLean.Impl.ISA.X86.EvalPubKeyDerLeave

/-!
  # Preserving the DER frame through the compact initializer

  The parser's four saved registers, guard and link lie above its
  zero input and below the verifier's separate output. Consequently
  every admissible scratch and output write preserves all six words.

  Checked claims:
  * The parser's prologue saves the exact six words used by its RET.
  * The zero input, nested call and response leave the words intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

variable {e q w out : State}

/-- The DER guard, four original registers and verifier return link
are simultaneously present in the current memory. -/
def DerSaved (e : State) (m : Memory) : Prop :=
  readLE m (derSP + 72) 8 = readLE m (0x6000 + 40) 8 ∧
  readLE m (derSP + 88) 8 = e.regs 3 ∧ readLE m (derSP + 96) 8 = e.regs 5 ∧
  readLE m (derSP + 104) 8 = e.regs 12 ∧ readLE m (derSP + 112) 8 = e.regs 13 ∧
  readLE m (derSP + 120) 8 = coreAMD64PubKeyVerifyBase + 165

/-- The incoming verifier link and all saved register values are
present beside the actual thread guard after the DER prologue. -/
theorem AtDerEntry.savedWords (h : AtDerEntry signature y b e) :
    DerSaved e (derSaves e.mem derSP e.regs (readLE e.mem (0x6000 + 40) 8)) := by
  simp (disch := first | apply separate <;> decide | fail) only
    [DerSaved, derSaves, DisjointRead.read_store, Scan.read_eight, h.stack.2, and_self]

/-- The compact input and link lie below all six saved words. -/
theorem DerSaved.afterClear (h : DerSaved e m) (frame : Scan.Framed m heap 0x27000 784) :
    DerSaved e heap := by
  unfold Scan.Framed at frame
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [DerSaved, frame] using h

/-- Any admitted initialization reply leaves the DER return words
untouched even when it changes every scratch byte and its output. -/
theorem DerSaved.afterReply (h : DerSaved e k.mem) (call : CompactRequest k)
    (reply : CompactReply k q) : DerSaved e q.mem := by
  have frame := reply.zeroes.frame
  rw [call.2.1, call.2.2.1] at frame
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [DerSaved, frame] using h

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
