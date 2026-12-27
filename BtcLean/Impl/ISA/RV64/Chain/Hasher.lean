import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # The calls of the SHA-256 hasher in Core on RV64

  Core hashes a message piece by piece with an object of 104 bytes. The
  functions `CSHA256::CSHA256`, `Write`, `Finalize` and `Reset` stay outside
  the proof. Their contract is the one that the proofs of the script checks
  use. A function may use 4 KiB below the stack pointer.

  Checked claims:
  * `leads_hasher`, `leads_hasherReset`: the object holds the empty message.
  * `leads_hasherWrite`: the bytes at A1 come after the message.
  * `leads_hasherFinalize`: the digest of the message is at A1.
  * `spells_number`: a stored number of 32 bits is its encoding on the wire.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize (Codec encodeBitVecLE encodeBitVecLE_length)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Sha (Buffered)
open CoreSha (Service Entry Back)
open Wide

/-- The linked code of each service of the hasher. -/
def hasherImage (k : Service) : CodeImage := ⟨k.base, k.code⟩

variable {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word} {a : Word}
  {n al : Nat} {rs : List (Word × Nat)} {bytes input : List UInt8}

/-- The message in a hasher survives changes elsewhere. -/
theorem buffered_across (h : Buffered m a bytes) (changes : Changes rs m heap)
    (gap : Clear rs a 104) : Buffered heap a bytes := h.changes changes gap

/-- The bytes at an address survive changes elsewhere. -/
theorem spells_across (h : Spells a bytes m) (changes : Changes rs m heap)
    (length : bytes.length = n) (gap : Clear rs a n) : Spells a bytes heap := fun i lt =>
  (changes.byte gap (length ▸ lt)).trans (h i lt)

/-- The byte `i` of a little-endian encoding. -/
private theorem encoded_byte : ∀ {k : Nat} (v : BitVec (8 * k)) (i : Nat)
    (lt : i < (encodeBitVecLE k v).length),
    (encodeBitVecLE k v)[i].toBitVec = (v >>> (8 * i)).setWidth 8
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | k + 1, v, 0, _ => by simp [encodeBitVecLE]
  | k + 1, v, i + 1, lt => by
    have low : 8 * (i + 1) + 8 ≤ 8 * (k + 1) := by
      rw [encodeBitVecLE_length] at lt
      omega
    simp only [encodeBitVecLE, List.getElem_cons_succ]
    rw [encoded_byte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
      show 8 * i + j < 8 * k by omega, show 8 + (8 * i + j) = 8 * (i + 1) + j by omega]

/-- A stored number of 32 bits is its encoding on the wire. -/
theorem spells_number {x : UInt32} (h : readLE m a 4 = x.toBitVec.setWidth 64) :
    Spells a (Codec.encode x) m := fun i lt => by
  have size : (Codec.encode x).length = 4 := encodeBitVecLE_length 4 _
  have byte := encoded_byte (k := 4) x.toBitVec i lt
  refine Eq.trans ?_ byte.symm
  rw [size] at lt
  rw [← readLE_byte m a (by decide) lt, h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj,
    show 8 * i + j < 64 by omega, decide_true, Bool.true_and]

/-- The places of a call: the stack for the called function and the hasher. -/
structure HasherSite (p : Permissions) (r : Nat → Word) : Prop where
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack for the called function. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)
  /-- The object. -/
  object : Owned p.readable p.writable 8 (r 10, 104)
  /-- It is not on the stack of the called function. -/
  gap : Apart (r 2 - 4096#64, 4096) (r 10, 104)

private theorem entry (site : HasherSite p r) (code : Linked p hasherImage m) (k : Service) :
    Entry p ⟨k.base, r, m⟩ k ∧ CoreSha.Receiver p ⟨k.base, r, m⟩ := by
  obtain ⟨link, stack, object, gap⟩ := site
  refine ⟨⟨rfl, code k, ?_, link, stack.read, stack.write⟩, object.aligned, object.read,
    object.write, gap.reads⟩
  have := stack.aligned
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
  omega

/-- The constructor. -/
theorem leads_hasher (cover : lib.Covers (CoreSha.library p)) (code : Linked p hasherImage m)
    (site : HasherSite p r) :
    Leads p lib ⟨Service.construct.base, r, m⟩ (Returned ⟨Service.construct.base, r, m⟩
      [(r 2 - 4096#64, 4096), (r 10, 104)] fun _ heap => Buffered heap (r 10) []) := by
  have ⟨at_, object⟩ := entry site code .construct
  obtain ⟨ready, live, allowed⟩ := cover _ ⟨.construct, at_, object⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, effect⟩ := all .construct rfl
  exact ⟨back, changes, effect⟩

/-- `Reset`. -/
theorem leads_hasherReset (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r) :
    Leads p lib ⟨Service.reset.base, r, m⟩ (Returned ⟨Service.reset.base, r, m⟩
      [(r 2 - 4096#64, 4096), (r 10, 104)] fun q heap =>
        Buffered heap (r 10) [] ∧ q 10 = r 10) := by
  have ⟨at_, object⟩ := entry site code .reset
  obtain ⟨ready, live, allowed⟩ := cover _ ⟨.reset, at_, object⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, effect⟩ := all .reset rfl
  exact ⟨back, changes, effect⟩

/-- `Write` appends the bytes at A1. -/
theorem leads_hasherWrite (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r) (prior : Buffered m (r 10) bytes)
    (text : Spells (r 11) input m) (length : input.length = n) (size : r 12 = BitVec.ofNat 64 n)
    (small : bytes.length + n < 2 ^ 64) (src : Shown p.readable al (r 11, n))
    (one : Apart (r 2 - 4096#64, 4096) (r 11, n)) (two : Apart (r 10, 104) (r 11, n)) :
    Leads p lib ⟨Service.write.base, r, m⟩ (Returned ⟨Service.write.base, r, m⟩
      [(r 2 - 4096#64, 4096), (r 10, 104)] fun q heap =>
        Buffered heap (r 10) (bytes ++ input) ∧ q 10 = r 10) := by
  have ⟨at_, object⟩ := entry site code .write
  have count : (r 12).toNat = n := by rw [size, toNat_small (by omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.write.base, r, m⟩ ⟨.write, at_, object, by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [count]
    · exact src.read
    · exact two.reads
    · exact one.reads⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, absorbed, same⟩ := all .write rfl
  refine ⟨back, changes, ?_, same⟩
  have reads := ShaReply.reads (size.trans (by rw [length])) (by omega) text
  have := absorbed bytes prior
  simp only [reads] at this
  exact this (by omega)

/-- `Finalize` stores the digest at A1. The hasher must be reset before the
next message. -/
theorem leads_hasherFinalize (cover : lib.Covers (CoreSha.library p))
    (code : Linked p hasherImage m) (site : HasherSite p r) (prior : Buffered m (r 10) bytes)
    (dst : Owned p.readable p.writable al (r 11, 32))
    (one : Apart (r 2 - 4096#64, 4096) (r 11, 32)) (two : Apart (r 10, 104) (r 11, 32)) :
    Leads p lib ⟨Service.finalize.base, r, m⟩ (Returned ⟨Service.finalize.base, r, m⟩
      [(r 2 - 4096#64, 4096), (r 10, 104), (r 11, 32)] fun _ heap =>
        Spells (r 11) (Sha256.sha256 bytes) heap) := by
  have ⟨at_, object⟩ := entry site code .finalize
  obtain ⟨ready, live, allowed⟩ := cover ⟨Service.finalize.base, r, m⟩ ⟨.finalize, at_, object,
    dst.write, two.reads, one.reads⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, all⟩ := allowed t reply
  obtain ⟨changes, effect⟩ := all .finalize rfl
  refine ⟨back, changes, spells_of_bytesAt ?_⟩
  rw [Sha256.sha256_length]
  exact effect bytes prior

end BtcLean.Impl.ISA.RV64.Chain
