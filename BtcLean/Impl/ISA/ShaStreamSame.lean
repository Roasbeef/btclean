import BtcLean.Impl.ISA.ShaStream

/-!
  # Two messages with the same SHA-256 stream

  The bytes of a digest do not determine the message. They do determine what later writes lead
  to.

  Checked claims:
  * If one digest covers two messages, then it covers both after the same bytes are added to
    each of them.
-/

namespace BtcLean.Impl.ISA.ShaStream

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m out : Memory} {d : Word} {a b x : List UInt8}

private theorem length_same (one : At m d a) (two : At m d b) : a.length = b.length := by
  have same := congrArg BitVec.toNat (one.total.symm.trans two.total)
  have := one.bound
  have := two.bound
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at same
  omega

private theorem pending_same (one : At m d a) (two : At m d b) :
    Sha256.pending a = Sha256.pending b := by
  refine List.ext_getElem ?_ fun j left right => ?_
  · rw [Sha256.pending_length, Sha256.pending_length, length_same one two]
  exact UInt8.toBitVec_inj.mp ((one.tail j left).symm.trans (two.tail j right))

private theorem running_same (one : At m d a) (two : At m d b) :
    Sha256.running a = Sha256.running b := by
  have left := Sha256.running_size a
  have right := Sha256.running_size b
  refine Array.ext (left.trans right.symm) fun j lt lt' => ?_
  have limb := (one.limbs ⟨j, left ▸ lt⟩).symm.trans (two.limbs ⟨j, left ▸ lt⟩)
  dsimp only at limb
  rw [getElem!_pos (Sha256.running a) j lt, getElem!_pos (Sha256.running b) j lt'] at limb
  exact UInt32.toBitVec_inj.mp limb

/-- What a write leads to is the same for all messages of the digest. -/
theorem At.append_same (one : At m d a) (two : At m d b) (done : At out d (a ++ x)) :
    At out d (b ++ x) := by
  have len : (a ++ x).length = (b ++ x).length := by
    rw [List.length_append, List.length_append, length_same one two]
  have pend : Sha256.pending (a ++ x) = Sha256.pending (b ++ x) := by
    rw [Sha256.pending_append, pending_same one two, ← Sha256.pending_append]
  have run : Sha256.running (a ++ x) = Sha256.running (b ++ x) := by
    rw [Sha256.running_append, running_same one two, pending_same one two,
      ← Sha256.running_append]
  exact {
    bound := len ▸ done.bound
    limbs := run ▸ done.limbs
    tail := pend ▸ done.tail
    used := pend ▸ done.used
    total := len ▸ done.total
    variant := done.variant }

end BtcLean.Impl.ISA.ShaStream
