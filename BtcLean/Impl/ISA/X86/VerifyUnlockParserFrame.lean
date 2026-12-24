import BtcLean.Impl.ISA.X86.VerifyUnlockParserImages
import BtcLean.Impl.ISA.X86.VerifyUnlockParserReply

/-!
  # Saving the x86-64 public key verifier's return frame

  The verifier, both parser calls and the DER routine may write below
  the checker. The five words starting at verifier +136 must survive
  those nested calls. The caller link is the last word of this frame.

  Checked claims:
  * The verifier's prologue saves all five words in the expected order.
  * The two parser contracts allow no writes into these words.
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

/-- The stack holds the thread guard, RBX, RBP, R12 and checker return link. -/
def VerifySaved (y : State) (m : Memory) : Prop :=
  readLE m (verifySP + 136) 8 = readLE m (0x6000 + 40) 8 ∧
  readLE m (verifySP + 144) 8 = y.regs 3 ∧ readLE m (verifySP + 152) 8 = y.regs 5 ∧
  readLE m (verifySP + 160) 8 = y.regs 12 ∧
  readLE m (verifySP + 168) 8 = coreAMD64CheckECDSASignatureBase + 432

/-- The verifier keeps both local operand pointers and the script register. -/
def VerifyLive (y t : State) : Prop :=
  t.regs 3 = y.regs 13 ∧ t.regs 5 = y.regs 12 ∧ t.regs 13 = y.regs 13 ∧
  t.regs 14 = y.regs 14 ∧ t.regs 15 = y.regs 15 ∧ t.fsBase = 0x6000

/-- The call and three verifier pushes preserve the guard and checker link. -/
theorem verifySaved {r : Nat → Word}
    (link : readLE m (verifySP + 168) 8 = coreAMD64CheckECDSASignatureBase + 432)
    (bx : r 3 = y.regs 3) (bp : r 5 = y.regs 5) (result : r 12 = y.regs 12) :
    VerifySaved y (saves m verifySP r (readLE m (0x6000 + 40) 8)) := by
  simp (disch := first | apply separate <;> decide | fail) only
    [VerifySaved, saves, DisjointRead.read_store, Scan.read_eight, bx, bp, result, link, and_self]

/-- The two local objects and all lower calls end below the saved words. -/
theorem VerifySaved.after (h : VerifySaved y m) (change : Scan.Framed m heap 0x27000 984) :
    VerifySaved y heap := by
  unfold Scan.Framed at change
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [VerifySaved, change] using h

/-- The key parser may change scratch and its own first local object. -/
theorem PublicRequest.frame {code : Nat} {output : List UInt8}
    (h : PublicRequest key s) (reply : ParserReply s t code output) :
    Scan.Framed s.mem t.mem 0x27000 984 := by
  intro a n gap
  apply reply.frame
  · rw [h.2.1]
    exact fun j hj => (by decide : (verifySP - 8).toNat - 0x27000 ≤ 984).trans (gap j hj)
  rw [h.2.2.1]
  exact gap.storeField 848 64 (by decide)

/-- The initializer may change lower scratch and the second local
object. Its scratch stops below the DER link and all DER saves. -/
theorem CompactRequest.frame (h : CompactRequest s) (reply : CompactReply s t) :
    Scan.Framed s.mem t.mem 0x27000 984 := by
  intro a n gap
  apply reply.zeroes.frame
  · rw [h.2.1]
    exact fun j hj => (by decide : (derSP - 8).toNat - 0x27000 ≤ 984).trans (gap j hj)
  rw [h.2.2.1]
  exact gap.storeField 912 64 (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
