import BtcLean.Impl.ISA.Core.ShaFinalize
import BtcLean.Impl.ISA.Core.ShaExtend

/-!
  # Absorbing a given byte string into a Core SHA-256 receiver

  Write reads its input from one slice of memory. The helpers that
  serialize a count or a whole output write several slices. Each one
  adds a known byte string to the stream. This model takes that string
  as its argument and shares the receiver layout with Write.

  Checked claims:
  * Absorbing extends the represented message by exactly the input.
  * Write is the case where the input is read from memory.
  * The constructor model represents the empty message.
  * All reads outside the 104-byte receiver keep their values.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Sha256

variable {m : Memory} {ctx src len : Word} {bytes input : List UInt8}

/-- Process the old tail followed by the input, then save the chaining
words, the uncompressed suffix and the new byte count. -/
def absorb (m : Memory) (ctx : Word) (input : List UInt8) : Memory :=
  let data := bufferedBytes m ctx ++ input
  save (storeLE 8 (install m (ctx + 32) (pending data)) (ctx + 96)
    (readLE m (ctx + 96) 8 + word input.length)) ctx (rounds (chaining m ctx) (complete data))

/-- Write absorbs exactly the slice that it reads. -/
theorem extend_eq_absorb (m : Memory) (ctx src len : Word) :
    extend m ctx src len = absorb m ctx (ShaReply.argument m src len) := by
  have size : word (ShaReply.argument m src len).length = len := by
    simp [ShaReply.argument, word]
  rw [extend, absorb, size]

/-- Absorbing changes only the 104-byte receiver. -/
theorem absorbFramed (m : Memory) (ctx : Word) (input : List UInt8) :
    Framed m (absorb m ctx input) ctx 104 := by
  intro a n gap
  have kept : DisjointRead ctx 32 a n := by simpa using gap.storeField 0 32 (by decide)
  have fit : 32 + (pending (bufferedBytes m ctx ++ input)).length ≤ 104 := by
    rw [pending_length]
    omega
  unfold absorb
  exact (saveFramed _ _ _ _ _ kept).trans (((gap.storeField 96 8 (by decide)).read_store
    _ _).trans (installFramed _ _ _ _ _ (gap.storeField 32 _ fit)))

/-- The represented message grows by the input. -/
theorem Buffered.absorb (prior : Buffered m ctx bytes)
    (fits : bytes.length + input.length < 2 ^ 64) :
    Buffered (Sha.absorb m ctx input) ctx (bytes ++ input) := by
  have total : readLE m (ctx + 96) 8 + word input.length = word (bytes ++ input).length := by
    rw [prior.count, List.length_append, word, word, word, BitVec.ofNat_add]
  rw [Sha.absorb, prior.pendingBytes, prior.state, total, rounds_extend,
    ← pending_append bytes input]
  exact publishBuffered _ _ _ (by rwa [List.length_append])

/-- The constructor and Reset install the initial words and a zero count. -/
def reset (m : Memory) (ctx : Word) : Memory :=
  save (storeLE 8 (install m (ctx + 32) (pending [])) (ctx + 96) (word 0)) ctx
    (rounds initialHash (complete []))

/-- A new receiver represents the empty message. -/
theorem reset_buffered (m : Memory) (ctx : Word) : Buffered (reset m ctx) ctx [] :=
  publishBuffered m ctx [] (by decide)

/-- Construction changes only the 104-byte receiver. -/
theorem resetFramed (m : Memory) (ctx : Word) : Framed m (reset m ctx) ctx 104 := by
  intro a n gap
  have kept : DisjointRead ctx 32 a n := by simpa using gap.storeField 0 32 (by decide)
  unfold reset
  exact (saveFramed _ _ _ _ _ kept).trans (((gap.storeField 96 8 (by decide)).read_store
    _ _).trans (installFramed _ _ _ _ _ (gap.storeField 32 _ (by decide))))

end BtcLean.Impl.ISA.Core.Sha
