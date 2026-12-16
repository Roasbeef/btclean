import BtcLean.Impl.ISA.X86.VerifyUnlockDerParsed
import BtcLean.Impl.ISA.Core.SecpObjects

/-!
  # Every admitted x86-64 parser response on the two-field path

  The same representation interprets the initializer and second
  compact response. The resulting guarantee covers every permitted
  response at each call, with a witness at each reached request.
  It stops at the verifier's test of the DER result.

  Checked claims:
  * A parsed key and two unpadded in-range fields reach a successful
    DER return with both original objects available to the verifier.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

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

variable {tx : Tx} {i : Nat} {coin : Coin} {ptr address array : Word}
  {method : UInt8} {v x d : State}

/-- Under the same object representation, the initializer's actual
input and output satisfy the ordinary compact contract as well. -/
theorem CompactRequest.initial (h : CompactRequest w) (rep : Faithful encode sig)
    (reply : CompactReply w q) :
    CompactResult sig (ShaReply.argument w.mem (w.regs 2) 64) 1
      (ShaReply.argument q.mem (w.regs 6) 64) := by
  rw [ShaReply.reads (by rfl) (by decide) h.1.source.2, reply.zeroes.installedBytes]
  exact compact_zero rep.1

/-- Every permitted response sequence reaches the DER return, with
at least one response available at each of the three calls. -/
def PairChecked (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (y k : State) : Prop :=
  AtPublicParser key y k ∧ (∃ b, PublicReply encode k b) ∧
    ∀ b, PublicReply encode k b → ∃ e w, AtDerEntry signature y b e ∧ AtCompact e w ∧
      (∃ q, CompactReply w q) ∧ ∀ q, CompactReply w q →
        CompactResult sig (ShaReply.argument w.mem (w.regs 2) 64) 1
          (ShaReply.argument q.mem (w.regs 6) 64) ∧
        ∃ s, AtPair left right b e q s ∧ (∃ u, PairReply sig s u) ∧
          ∀ u, PairReply sig s u → ∃ out, ParsedDer sig left right y b e u out ∧
            KeyResult encode key 1 (ShaReply.argument out.mem verifySP 64)

/-- After the returned legacy hash, the checked verifier parses both
objects and recovers the actual key and scalar representations. -/
theorem LegacyHashReturn.parsePair
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v x t d y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) (parsed : Spend.keyParses key = true)
    (pair : Pair32 signature.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (rep : Faithful encode sig) :
    ∃ k, PairChecked encode sig signature key left right y k := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨k, call⟩ := h.publicParser size shape
  refine ⟨k, call, call.request.reply encode, ?_⟩
  intro b pub
  obtain ⟨e, entry⟩ := h.enterDer size bound parsed call pub
  obtain ⟨w, init⟩ := entry.compact h.memory.source size
  refine ⟨e, w, entry, init, init.request.reply, ?_⟩
  intro q cleared
  obtain ⟨c, filled⟩ := init.fill entry h.memory.source size pair first second cleared
  obtain ⟨s, called⟩ := filled.call entry h.memory.source size
  refine ⟨init.request.initial rep cleared, s, called, called.request.reply sig, ?_⟩
  intro u compact
  obtain ⟨out, ok⟩ := called.success entry h.memory.source size pair lo hi compact
  refine ⟨out, ok, ?_⟩
  rw [ok.publicKey]
  exact call.keyObject parsed pub

/-- At least one complete parser trace reaches the checked successful
DER return, preserving the actual request and every service response. -/
theorem PairChecked.witness (h : PairChecked encode sig signature key left right y k) :
    ∃ b e w q s u out, AtPublicParser key y k ∧ PublicReply encode k b ∧
      AtDerEntry signature y b e ∧ AtCompact e w ∧ CompactReply w q ∧
      AtPair left right b e q s ∧ PairReply sig s u ∧ ParsedDer sig left right y b e u out ∧
      KeyResult encode key 1 (ShaReply.argument out.mem verifySP 64) := by
  obtain ⟨call, ⟨b, pub⟩, all⟩ := h
  obtain ⟨e, w, entry, init, ⟨q, zero⟩, run⟩ := all b pub
  obtain ⟨_, s, pair, ⟨u, reply⟩, done⟩ := run q zero
  obtain ⟨out, ok, pk⟩ := done u reply
  exact ⟨b, e, w, q, s, u, out, call, pub, entry, init, zero, pair, reply, ok, pk⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
