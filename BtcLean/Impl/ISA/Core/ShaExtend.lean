import BtcLean.Impl.ISA.Core.ShaAppend

/-!
  # Incremental Core SHA-256 writes

  The receiver's words, pending prefix and count supply the state
  for the next write. The service reads the new slice from the
  caller's memory before publishing the updated receiver.

  Checked claims:
  * On the initialized receiver the service agrees with the first write.
  * Every other read outside the 104-byte receiver is preserved.
  * Appending any measured slice extends the represented message.
  * Finalizing after an append hashes the entire concatenation.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Sha256

variable {m heap : Memory} {ctx src len : Word} {bytes input : List UInt8}

/-- Compress the blocks formed by the old tail and the new argument.
Save the uncompressed suffix and the full cumulative byte count. -/
def extend (m : Memory) (ctx src len : Word) : Memory :=
  let data := bufferedBytes m ctx ++ ShaReply.argument m src len
  let tail := pending data
  let blocks := rounds (chaining m ctx) (complete data)
  let count := readLE m (ctx + 96) 8 + len
  save (storeLE 8 (install m (ctx + 32) tail) (ctx + 96) count) ctx blocks

/-- The initialized receiver represents the empty message. -/
theorem Initial.buffered (init : Initial m ctx) : Buffered m ctx [] :=
  ⟨init.words, init.2, by decide, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

/-- On a fresh receiver this agrees with the original first-write
contract for exactly the same bytes and destination. -/
theorem Initial.extend_eq (init : Initial m ctx) :
    extend m ctx src len = write m ctx src len := by
  rw [extend, bufferedBytes, init.2, show (0 : Word) + len = len by simp]
  have empty : ShaReply.argument m (ctx + 32) (word ((0 : Word).toNat % 64)) = [] := by rfl
  rw [empty, List.nil_append]
  rfl

/-- Updating the stream changes only the 104-byte receiver. -/
theorem extendFramed (m : Memory) (ctx src len : Word) :
    Framed m (extend m ctx src len) ctx 104 := by
  intro a n gap
  have kept : DisjointRead ctx 32 a n := by simpa using gap.storeField 0 32 (by decide)
  have fit : 32 + (pending (bufferedBytes m ctx ++ ShaReply.argument m src len)).length ≤ 104 := by
    rw [pending_length]
    omega
  unfold extend
  exact (saveFramed _ _ _ _ _ kept).trans (((gap.storeField 96 8 (by decide)).read_store
    _ _).trans (installFramed _ _ _ _ _ (gap.storeField 32 _ fit)))

/-- Publishing the chaining words, count and pending bytes of a message
gives a receiver that represents it. -/
theorem publishBuffered (m : Memory) (ctx : Word) (bytes : List UInt8)
    (bound : bytes.length < 2 ^ 64) :
    Buffered (save (storeLE 8 (install m (ctx + 32) (pending bytes)) (ctx + 96)
      (word bytes.length)) ctx (rounds initialHash (complete bytes))) ctx bytes := by
  have short : (pending bytes).length < 64 := by rw [pending_length]; omega
  let heap := install m (ctx + 32) (pending bytes)
  let out := storeLE 8 heap (ctx + 96) (word bytes.length)
  let state := rounds initialHash (complete bytes)
  have stateSize : state.size = 8 := sizeRounds (by rfl) _
  have unchanged := saveFramed out ctx state
  have apart : DisjointRead ctx 32 (ctx + 96) 8 := by
    simpa using DisjointRead.atOffsets ctx
      (dst := 0) (src := 96) (width := 32) (count := 8) (by decide)
  refine ⟨chaining_save out ctx stateSize, ?_, bound, ?_⟩
  · exact (unchanged _ _ apart).trans (Scan.read_eight ..)
  intro i hi
  have first : DisjointRead ctx 32 (ctx + 32) 64 := by
    simpa using DisjointRead.atOffsets ctx
      (dst := 0) (src := 32) (width := 32) (count := 64) (by decide)
  have last : DisjointRead (ctx + 96) 8 (ctx + 32) 64 :=
    DisjointRead.atOffsets ctx (by decide)
  have kept : Framed heap out (ctx + 96) 8 := fun _ _ gap => gap.read_store _ _
  have lt := hi.trans short
  exact (unchanged.byte first lt).trans ((kept.byte last lt).trans
    (installed _ _ (by omega) i hi))

/-- A write extends the current message by exactly the input bytes
read at this call, as long as the total count is representable. -/
theorem Buffered.extend (prior : Buffered m ctx bytes)
    (fits : bytes.length + input.length < 2 ^ 64)
    (actual : ShaReply.argument m src len = input) :
    Buffered (Sha.extend m ctx src len) ctx (bytes ++ input) := by
  have length := congrArg List.length actual
  simp only [ShaReply.argument, List.length_ofFn] at length
  have total : readLE m (ctx + 96) 8 + len = word (bytes ++ input).length := by
    rw [prior.count, List.length_append, word, word, BitVec.ofNat_add, ← length]
    simp
  rw [Sha.extend, prior.pendingBytes, prior.state, actual, total, rounds_extend,
    ← pending_append bytes input]
  exact publishBuffered _ _ _ (by rwa [List.length_append])

/-- Finalizing the extended receiver yields the SHA-256 state of all
bytes in order, even when the last write spans several blocks. -/
theorem Buffered.finish_extend (prior : Buffered m ctx bytes)
    (fits : bytes.length + input.length < 2 ^ 64)
    (actual : ShaReply.argument m src len = input) :
    Sha.finish (Sha.extend m ctx src len) ctx = sha256State (bytes ++ input) :=
  (prior.extend fits actual).finish

end BtcLean.Impl.ISA.Core.Sha
