import BtcLean.Impl.ISA.X86.VerifyUnlockDerCompact
import BtcLean.Impl.ISA.X86.EvalPubKeyDerInput

/-!
  # The x86-64 verifier's live public key object

  The verifier holds the public key immediately above the DER parser's
  frame. Compact parsing may change scratch and the signature object,
  leaving the entire public key between those ranges unchanged.

  Checked claims:
  * The DER prologue and compact initializer preserve the public key.
  * Any parser reply with the same scratch bound and destination
    preserves the 64 bytes as well.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}

/-- Equal byte reads give the same argument at a fixed pointer and count. -/
theorem sameArgument {ptr count : Word}
    (same : ∀ i, i < count.toNat → heap (ptr + word i) = m (ptr + word i)) :
    ShaReply.argument heap ptr count = ShaReply.argument m ptr count := by
  unfold ShaReply.argument
  congr 1
  funext i
  rw [same i i.isLt]

/-- Frames below the verifier's first local object preserve every key byte. -/
theorem belowKey {n : Nat} (frame : Scan.Framed m heap 0x27000 n) (small : n ≤ 848) :
    ShaReply.argument heap verifySP 64 = ShaReply.argument m verifySP 64 := by
  have gap : DisjointRead 0x27000 848 verifySP 64 :=
    separate (by decide) (by decide) (by decide)
  have low : DisjointRead 0x27000 n verifySP 64 := fun i hi => small.trans (gap i hi)
  exact sameArgument fun _ hi => frame.byte low hi

/-- Writes below the verifier and to its second object leave the first
object unchanged, including when the service changes its entire scratch. -/
theorem ParserReply.keepsKey {code : Nat} {output : List UInt8}
    (reply : ParserReply s t code output)
    (top : (s.regs 4).toNat - 0x27000 ≤ 848) (dest : s.regs 6 = verifySP + 64) :
    ShaReply.argument t.mem verifySP 64 = ShaReply.argument s.mem verifySP 64 := by
  have low : DisjointRead 0x27000 848 verifySP 64 :=
    separate (by decide) (by decide) (by decide)
  have high : DisjointRead (s.regs 6) 64 verifySP 64 := by
    rw [dest]
    exact separate (by decide) (by decide) (by decide)
  apply sameArgument
  intro i hi
  have fit : i + 1 ≤ 64 := hi
  have eq := reply.frame _ _ (fun j hj => top.trans (low.field i 1 fit j hj))
    (high.field i 1 fit)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The original public key object is intact after the initializer returns. -/
theorem AtCompact.keepsKey (h : AtCompact e w) (entry : AtDerEntry signature y b e)
    (reply : CompactReply w q) :
    ShaReply.argument q.mem verifySP 64 = ShaReply.argument b.mem verifySP 64 := by
  have ok := reply.zeroes.keepsKey (by rw [h.request.2.1]; decide) h.request.2.2.1
  exact ok.trans ((belowKey h.beforeKey le_rfl).trans (belowKey entry.beforeKey le_rfl))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
