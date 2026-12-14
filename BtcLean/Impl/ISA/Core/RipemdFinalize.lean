import BtcLean.Impl.ISA.Core.RipemdWrite

/-!
  # Core's RIPEMD-160 Finalize after a single Write

  The precondition requires the five IV words and a buffered
  32-byte message. There is no earlier chaining state. Finalize
  reads the message from this receiver and pads one block.

  Checked claims:
  * The output matches RIPEMD-160 of the buffered message.
  * All reads outside the 96-byte receiver and 20-byte output survive.
-/

namespace BtcLean.Impl.ISA.Core.Ripemd

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Ripemd160

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {n : Nat}

/-- Read only the occupied bytes of the initialized receiver. -/
def input (m : Memory) (ctx : Word) : List UInt8 :=
  ShaReply.argument m (ctx + 20) (readLE m (ctx + 88) 8)

/-- The Core count selects exactly the 32 digest bytes delivered by Write. -/
theorem Buffered.input (h : Buffered m ctx bytes) :
    Ripemd.input m ctx = bytes := by
  exact ShaReply.reads (by rw [h.1.2, h.2.1]; rfl) (by rw [h.2.1]; decide) h.2.2

/-- Finalize compresses the one pending message block from the IV.
It writes the digest to the output and leaves the receiver holding
the same words, the final padded block and the padded byte count. -/
def finalize (m : Memory) (ctx dest : Word) : Memory :=
  let data := input m ctx
  let digest := ripemd160 data
  let out := Sha.install m dest digest
  let block := Sha.install out (ctx + 20) ((pad data).take 64)
  storeLE 8 (Sha.install block ctx digest) (ctx + 88) 64

/-- Once the digest has been installed, every remaining write is
internal to the RIPEMD-160 receiver. -/
theorem finalizeFramed (m : Memory) (ctx dest : Word) :
    Framed (Sha.install m dest (ripemd160 (input m ctx))) (finalize m ctx dest) ctx 96 := by
  intro a n gap
  have words : DisjointRead ctx (ripemd160 (input m ctx)).length a n := by
    rw [ripemd160_length]
    simpa using gap.storeField 0 20 (by decide)
  have block : 20 + ((pad (input m ctx)).take 64).length ≤ 96 := by
    rw [List.length_take]
    omega
  unfold finalize
  exact ((gap.storeField 88 8 (by decide)).read_store _ _).trans
    ((Sha.installFramed _ _ _ _ _ words).trans
      (Sha.installFramed _ _ _ _ _ (gap.storeField 20 _ block)))

/-- Finalize preserves all reads outside the receiver and destination. -/
theorem finalizeRead {a : Word} (ctxGap : DisjointRead ctx 96 a n)
    (dstGap : DisjointRead dest 20 a n) :
    readLE (finalize m ctx dest) a n = readLE m a n := by
  exact (finalizeFramed m ctx dest a n ctxGap).trans
    (Sha.installFramed _ _ _ _ _ (by rw [ripemd160_length]; exact dstGap))

/-- The message selected by the Core counter occupies one block
after padding, so the service stores the entire padded message. -/
theorem Buffered.block (h : Buffered m ctx bytes) :
    (pad (Ripemd.input m ctx)).length = 64 := by
  rw [h.input]
  simp only [pad, List.length_append, List.length_cons, List.length_replicate,
    List.length_reverse, h.2.1]
  rfl

/-- For the single pending message, each output byte agrees with
the independent RIPEMD-160 digest. -/
theorem Buffered.digest (h : Buffered m ctx bytes) (gap : DisjointRead ctx 96 dest 20)
    (i : Nat) (hi : i < (ripemd160 bytes).length) :
    finalize m ctx dest (dest + word i) = (ripemd160 bytes)[i].toBitVec := by
  rw [(finalizeFramed m ctx dest).byte gap (hi.trans_le (ripemd160_length bytes).le),
    h.input]
  exact Sha.installed m dest (by rw [ripemd160_length]; decide) i hi

end BtcLean.Impl.ISA.Core.Ripemd
