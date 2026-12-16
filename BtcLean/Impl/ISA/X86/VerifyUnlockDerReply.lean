import BtcLean.Impl.ISA.X86.VerifyUnlockDerPair
import BtcLean.Impl.ISA.Core.SecpCompact

/-!
  # Reply to the x86-64 populated compact parser call

  The service reads 64 bytes at RDX. A successful reply writes a
  signature object at RSI and returns one in EAX. Every register
  and memory effect outside the service's obligations remains free.

  Checked claims:
  * Every populated request admits a reply.
  * For two in-range fields all replies install the same signature
    object in the second local slot and return code one.
  * The returned SEC1 object represents the submitted public key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out : State} {code : Nat} {output : List UInt8}

/-- The compact service relates the actual input to a single return
code and output, subject to the parser's ABI response contract. -/
def PairReply (sig : Nat → Nat → Vector UInt8 64) (s t : State) : Prop :=
  ∃ code output, CompactResult sig (ShaReply.argument s.mem (s.regs 2) 64) code output ∧
    ParserReply s t code output

/-- The result object is exactly the 64 bytes at the incoming destination. -/
theorem ParserReply.installedBytes (h : ParserReply s t code output) :
    ShaReply.argument t.mem (s.regs 6) 64 = output :=
  ShaReply.reads (by rw [h.object.1]; rfl) (by rw [h.object.1]; decide) h.object.2

/-- At a successful key parse the verifier's first slot contains the
public key object for the submitted key. -/
theorem AtPublicParser.keyObject (h : AtPublicParser key y k) (parsed : Spend.keyParses key = true)
    (reply : PublicReply encode k b) :
    KeyResult encode key 1 (ShaReply.argument b.mem verifySP 64) := by
  obtain ⟨c, bytes, result, post⟩ := reply
  rw [ShaReply.reads h.request.2.2.2.2 (by have := h.bound; omega) h.request.1.source.2] at result
  have ok := result.1
  rw [keyCode, parsed] at ok
  rw [← h.request.2.2.1, post.installedBytes, ← show c = 1 from ok]
  exact result

/-- Every checked request, including an overflowing input, has a response. -/
theorem PairRequest.reply {input : List UInt8} (h : PairRequest input s)
    (sig : Nat → Nat → Vector UInt8 64) : ∃ t, PairReply sig s t := by
  obtain ⟨ok, size⟩ := compactResult sig h.2.2.2.2
  obtain ⟨t, post⟩ := ParserReply.realize s h.1.aligned.1 (compactCode input)
    (compactOutput sig input) size
  refine ⟨t, _, _, ?_, post⟩
  rw [h.bytes]
  exact ok

/-- The two exact in-range fields force code one and their represented
scalar pair at the incoming destination for every admitted response. -/
theorem PairRequest.parsed {body : List UInt8} (h : PairRequest (left ++ right) s)
    (pair : Pair32 body left right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (reply : PairReply sig s t) :
    ParserReply s t 1 (sig (natOfBytes left) (natOfBytes right)).toList := by
  obtain ⟨c, bytes, result, post⟩ := reply
  rw [h.bytes] at result
  obtain ⟨rfl, rfl⟩ := (pair.compact lo hi).mp result
  exact post

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
