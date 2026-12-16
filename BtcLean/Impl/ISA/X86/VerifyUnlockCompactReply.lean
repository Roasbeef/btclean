import BtcLean.Impl.ISA.X86.VerifyUnlockCompactCall

/-!
  # The nested SHA service in CompactSize

  A write can overwrite its full scratch area. The local count and
  receiver in the two callee-saved registers stay available, and the
  helper's frame is still present for the real guard comparison.

  Checked claims:
  * Each scratch memory admits a response, and every response retains
    the helper state with exactly the extended input prefix.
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

variable {link : Word}

/-- A scalar write includes its checked call site, admitted service
response, and updated prefix in the actual receiver. -/
def CompactWrite (s out : State) (link : Word) (bytes data : List UInt8)
    (scratch : Memory) : Prop :=
  ∃ call, CompactCall s call link data ∧
    WriterReceipt bytes data compactLink link scratch call out

/-- A CompactSize write returns at the saved site. -/
theorem CompactWrite.pc (h : CompactWrite s out link bytes data scratch) : out.pc = link := by
  obtain ⟨_, _, reply⟩ := h
  exact reply.pc

/-- Every admitted SHA response preserves the helper frame and advances
the buffered prefix by the supplied bytes. Each scratch has a response. -/
theorem CompactLive.respond (h : CompactLive start s n bytes)
    (port : CompactCall s call link data)
    (fits : bytes.length + data.length < 2 ^ 64) (scratch : Memory) :
    (∃ out, writerReply scratch call = some out) ∧
    ∀ out, writerReply scratch call = some out →
      CompactWrite s out link bytes data scratch ∧ CompactLive start out n (bytes ++ data) := by
  have prior := h.data.after port.frame (separate (by decide) (by decide) (by decide))
  obtain ⟨out, reply⟩ := port.entry.extend prior port.actual fits scratch
  refine ⟨⟨out, reply.reply⟩, ?_⟩
  intro other accepted
  obtain rfl := Option.some.inj (accepted.symm.trans reply.reply)
  obtain ⟨a, b, c, d, e, f⟩ := port.kept
  obtain ⟨ra, rb, rc, rd, re, rf⟩ := reply.kept
  obtain ⟨x, y, z, w⟩ := h.kept
  have same (addr : Word) (k : Nat) (low : DisjointRead (scratchAt compactLink) 4128 addr k)
      (obj : DisjointRead writerContext 104 addr k) : readLE other.mem addr k =
        readLE s.mem addr k :=
    (reply.frame _ _ (by simpa using low.storeField 0 4096 (by decide)) obj).trans
      (port.frame _ _ (low.storeField 4096 32 (by decide)))
  refine ⟨⟨call, port, reply⟩, reply.result.1,
    ⟨ra.trans (a.trans h.args.1), rb.trans (b.trans h.args.2)⟩,
    ⟨rc.trans (c.trans x), rd.trans (d.trans y), re.trans (e.trans z), rf.trans (f.trans w)⟩,
    reply.thread, ?_, ?_, reply.data⟩
  · obtain ⟨bx, bp, guard⟩ := h.slots
    refine ⟨(same _ _ ?_ ?_).trans bx, (same _ _ ?_ ?_).trans bp,
      (same _ _ ?_ ?_).trans guard⟩
    all_goals exact separate (by decide) (by decide) (by decide)
  intro addr k low obj
  exact (same _ _ (by simpa using low.storeField 0 4128 (by decide)) obj).trans
    (h.frame _ _ low obj)

/-- For arbitrary scratch bytes there is a complete checked write
to the next local continuation with the expected SHA state. -/
theorem CompactLive.write (h : CompactLive start s n bytes)
    (port : CompactCall s call link data)
    (fits : bytes.length + data.length < 2 ^ 64) (scratch : Memory) :
    ∃ out, CompactWrite s out link bytes data scratch ∧
      CompactLive start out n (bytes ++ data) := by
  obtain ⟨⟨out, ok⟩, all⟩ := h.respond port fits scratch
  exact ⟨out, all out ok⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
