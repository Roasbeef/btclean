import BtcLean.Impl.ISA.Core.ShaWrite

/-!
  # Core's SHA-256 Finalize service

  Finalize reads the chaining state, count and pending bytes left by
  Write. It takes neither a message nor a digest as an argument.
  Stack scratch lies outside this shared receiver and output model.

  Checked claims:
  * The padding and resumed compression yield the independent SHA-256
    state for the original input bytes.
  * Every digest byte reaches its destination.
  * The model preserves reads outside the receiver and destination.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Sha256

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {n : Nat}

/-- Recover the occupied buffer from the receiver's total byte count
and append the SHA padding for the entire message. -/
def finalBlocks (m : Memory) (ctx : Word) : List UInt8 :=
  let count := (readLE m (ctx + 96) 8).toNat
  ShaReply.argument m (ctx + 32) (word (count % 64)) ++ padding count

/-- Finalize resumes solely from the current receiver bytes. -/
def finish (m : Memory) (ctx : Word) :=
  rounds (chaining m ctx) (finalBlocks m ctx)

/-- Finalize reads precisely the original uncompressed suffix
and pads according to the full message length. -/
theorem Buffered.padded (h : Buffered m ctx bytes) :
    finalBlocks m ctx = pending bytes ++ padding bytes.length := by
  have count : (readLE m (ctx + 96) 8).toNat = bytes.length := by
    rw [h.count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.fits]
  have fit : (pending bytes).length < 2 ^ 64 := by rw [pending_length]; omega
  simp only [finalBlocks, count, ← pending_length, ShaReply.reads rfl fit h.buffer]

/-- Finalizing a buffered receiver yields the independent final
state for the original bytes read by Write. -/
theorem Buffered.finish (h : Buffered m ctx bytes) :
    Sha.finish m ctx = sha256State bytes := by
  rw [Sha.finish, h.state, h.padded, resume]

/-- The output is the big-endian digest and the receiver retains its
final words, padded count and last block. -/
def finalize (m : Memory) (ctx dest : Word) : Memory :=
  let state := finish m ctx
  let count := readLE m (ctx + 96) 8
  let used := count + word (padding count.toNat).length
  let data := finalBlocks m ctx
  let tail := data.drop (data.length - 64)
  let out := install m dest (stateBytes state)
  save (storeLE 8 (install out (ctx + 32) tail) (ctx + 96) used) ctx state

/-- After writing the digest, only the receiver can change. -/
theorem finalizeFramed (m : Memory) (ctx dest : Word) :
    Framed (install m dest (stateBytes (finish m ctx))) (finalize m ctx dest) ctx 104 := by
  intro a n gap
  have kept : DisjointRead ctx 32 a n := by simpa using gap.storeField 0 32 (by decide)
  let data := finalBlocks m ctx
  have fit : 32 + (data.drop (data.length - 64)).length ≤ 104 := by
    rw [List.length_drop]
    omega
  unfold finalize
  exact (saveFramed _ _ _ _ _ kept).trans (((gap.storeField 96 8 (by decide)).read_store
    _ _).trans (installFramed _ _ _ _ _ (gap.storeField 32 _ fit)))

/-- Finalize places each SHA-256 output byte at the requested destination. -/
theorem Buffered.digest (h : Buffered m ctx bytes) (gap : DisjointRead ctx 104 dest 32)
    (i : Nat) (hi : i < (sha256 bytes).length) :
    finalize m ctx dest (dest + word i) = (sha256 bytes)[i].toBitVec := by
  have len := sha256_length bytes
  rw [(finalizeFramed m ctx dest).byte gap (hi.trans_le len.le), h.finish]
  exact installed m dest (by rw [len]; decide) i hi

/-- All reads outside the receiver and digest survive Finalize. -/
theorem finalizeRead {a : Word} (ctxGap : DisjointRead ctx 104 a n)
    (dstGap : DisjointRead dest 32 a n) :
    readLE (finalize m ctx dest) a n = readLE m a n := by
  have len : (stateBytes (finish m ctx)).length = 32 := by simp [stateBytes, wordBytes]
  exact (finalizeFramed m ctx dest a n ctxGap).trans (installFramed _ _ _ _ _
    (by rw [len]; exact dstGap))

end BtcLean.Impl.ISA.Core.Sha
