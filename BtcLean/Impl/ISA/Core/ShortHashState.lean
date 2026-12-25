import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Impl.ISA.Core.ShortHash

/-!
  # The receivers of Core's SHA-1 and RIPEMD-160

  Both classes store five chaining words, a buffer of 64 bytes at offset 20
  and the number of message bytes at offset 88. They have 96 bytes.

  Checked claims:
  * `Holds.digest_eq`: a receiver determines the digest of its message.
  * `Holds.changes`: writes elsewhere keep the message.
  * `publish_holds`: for every message there is a receiver.
-/

namespace BtcLean.Impl.ISA.Core.ShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core.Sha (complete pending pending_length install installed installFramed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {h : ShortHash} {m heap : Memory} {ctx : Word} {msg other : List UInt8}
  {rs : List (Word × Nat)}

/-- The receiver at `ctx` has processed the message `msg`. -/
structure Holds (h : ShortHash) (m : Memory) (ctx : Word) (msg : List UInt8) : Prop where
  /-- The chaining words after the whole blocks. -/
  state : ∀ i < 5, UInt32.ofBitVec ((readLE m (ctx + word (4 * i)) 4).truncate 32) =
    (h.rounds h.initial (complete msg))[i]!
  /-- The number of message bytes. -/
  count : readLE m (ctx + 88#64) 8 = word msg.length
  /-- It does not wrap. -/
  fits : msg.length < 2 ^ 64
  /-- The buffer holds the remainder. -/
  buffer : ∀ i (lt : i < (pending msg).length),
    m (ctx + 20#64 + word i) = (pending msg)[i].toBitVec

/-- Writes elsewhere keep the message. -/
theorem Holds.changes (held : Holds h m ctx msg) (keep : Changes rs m heap)
    (gap : Clear rs ctx 96) : Holds h heap ctx msg := by
  refine ⟨fun i lt => ?_, (keep.read (gap.field 88 8 (by decide))).trans held.count, held.fits,
    fun i lt => ?_⟩
  · have := keep.read (gap.field (4 * i) 4 (by omega))
    exact (congrArg (fun w : Word => UInt32.ofBitVec (w.truncate 32)) this).trans (held.state i lt)
  · have fit : 20 + (pending msg).length ≤ 96 := by
      rw [pending_length]
      omega
    exact (keep.byte (gap.field 20 _ fit) lt).trans (held.buffer i lt)

private theorem initial_size (h : ShortHash) : h.initial.size = 5 := by cases h <;> rfl

/-- Two messages in the same receiver have the same digest. -/
theorem Holds.digest_eq (one : Holds h m ctx msg) (two : Holds h m ctx other) :
    h.digest msg = h.digest other := by
  have state : h.rounds h.initial (complete msg) = h.rounds h.initial (complete other) := by
    have size (msg : List UInt8) := rounds_size h (initial_size h) (complete msg)
    refine Array.ext ((size _).trans (size _).symm) fun i lt lt' => ?_
    have five := lt.trans_eq (size _)
    have same := (one.state i five).symm.trans (two.state i five)
    rwa [getElem!_pos (h.rounds h.initial (complete msg)) i lt,
      getElem!_pos (h.rounds h.initial (complete other)) i lt'] at same
  have length : msg.length = other.length := by
    have := congrArg BitVec.toNat (one.count.symm.trans two.count)
    rwa [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt one.fits,
      Nat.mod_eq_of_lt two.fits] at this
  have rest : pending msg = pending other := by
    refine List.ext_getElem (by rw [pending_length, pending_length, length]) fun i lt lt' => ?_
    exact UInt8.toBitVec_inj.mp ((one.buffer i lt).symm.trans (two.buffer i lt'))
  rw [← resume h msg, ← resume h other, state, rest, length]

/-- The receiver after the message `msg`. -/
def publish (h : ShortHash) (m : Memory) (ctx : Word) (msg : List UInt8) : Memory :=
  storeLE 8 (install (Sha.save m ctx (h.rounds h.initial (complete msg) ++ #[0, 0, 0]))
    (ctx + 20#64) (pending msg)) (ctx + 88#64) (word msg.length)

/-- It changes only the receiver. -/
theorem publish_changes (h : ShortHash) (m : Memory) (ctx : Word) (msg : List UInt8) :
    Changes [(ctx, 96)] m (h.publish m ctx msg) := by
  have fit : 20 + (pending msg).length ≤ 96 := by
    rw [pending_length]
    omega
  have first (s : Array UInt32) : Changes [(ctx, 96)] m (Sha.save m ctx s) :=
    .framed (size := 96) (fun a n gap => Sha.saveFramed _ _ _ _ _ (by
      simpa using gap.storeField 0 32 (by decide))) (List.mem_singleton_self _)
  have second (heap : Memory) :
      Changes [(ctx, 96)] heap (install heap (ctx + 20#64) (pending msg)) :=
    .framed (size := 96) (fun a n gap => installFramed _ _ _ _ _ (gap.storeField 20 _ fit))
      (List.mem_singleton_self _)
  exact ((first _).trans (second _)).trans
    (.store (List.mem_singleton_self _) (off := 88) (by decide) rfl _ _)

/-- It holds the message. -/
theorem publish_holds (h : ShortHash) (m : Memory) (ctx : Word) (small : msg.length < 2 ^ 64) :
    Holds h (h.publish m ctx msg) ctx msg := by
  have five := rounds_size h (initial_size h) (complete msg)
  have short : (pending msg).length < 64 := by
    rw [pending_length]
    omega
  generalize states : h.rounds h.initial (complete msg) ++ #[0, 0, 0] = s
  have size : s.size = 8 := by simp [← states, five]
  have last (heap : Memory) : Changes [(ctx + 88#64, 8)] heap
      (storeLE 8 heap (ctx + 88#64) (word msg.length)) :=
    .store (List.mem_singleton_self _) (off := 0) (by decide) (by simp) _ _
  have tail (heap : Memory) : Changes [(ctx + 20#64, 64)] heap
      (install heap (ctx + 20#64) (pending msg)) :=
    .framed (size := 64) (fun a n gap => installFramed _ _ _ _ _ (by
      simpa using gap.storeField 0 (pending msg).length (by omega))) (List.mem_singleton_self _)
  unfold publish
  rw [states]
  refine ⟨fun i lt => ?_, Scan.read_eight .., small, fun i lt => ?_⟩
  · have word_eq : (word (4 * i)).toNat = 4 * i := by
      rw [word, BitVec.toNat_ofNat]
      omega
    have off (o : Word) (n : Nat) (big : 20 ≤ o.toNat) (fit : o.toNat + n ≤ 96) :
        Clear [(ctx + o, n)] (ctx + word (4 * i)) 4 :=
      .single (DisjointRead.atOffsets ctx fun j => by
        have := j.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, word_eq, BitVec.toNat_ofNat]
        omega)
    rw [(last _).read (off _ _ (by decide) (by decide)),
      (tail _).read (off _ _ (by decide) (by decide))]
    have whole := congrArg (·[i]!) (Sha.chaining_save m ctx size)
    simp only [Sha.chaining, ← states] at whole ⊢
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega),
      Array.getElem_ofFn, Array.getElem_append_left (by omega)] at whole
    rwa [getElem!_pos _ _ (by omega)]
  · have gap : Clear [(ctx + 88#64, 8)] (ctx + 20#64) 64 :=
      .single (DisjointRead.atOffsets ctx (by decide))
    exact ((last _).byte gap (lt.trans short)).trans (installed _ _ (by omega) i lt)

end BtcLean.Impl.ISA.Core.ShortHash
