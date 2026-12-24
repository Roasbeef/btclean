import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Script.Sighash.WitnessV0

/-!
  # Moving 32-byte hashes by words

  SignatureHash copies and clears its local hashes with four eight-byte
  words. On x86-64 each vector load or store counts as two of them.

  Checked claims:
  * Four copied words give the destination the source's 32 bytes.
  * Four zero words give the destination the BIP143 zero hash.
  * Neither changes a byte outside the 32-byte destination.
-/

namespace BtcLean.Impl.ISA.Core.Bip143

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open ShaReply (argument)

variable {m s heap : Memory} {a b dst src w0 w1 w2 w3 : Word}

/-- Four words stored at increasing addresses. -/
def put32 (m : Memory) (a w0 w1 w2 w3 : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m a w0) (a + 8#64) w1) (a + 16#64) w2) (a + 24#64) w3

/-- A slice splits at any offset. -/
theorem argument_add (m : Memory) (a : Word) (n k : Nat) (fit : n + k < 2 ^ 64) :
    argument m a (word (n + k)) = argument m a (word n) ++ argument m (a + word n) (word k) := by
  have size (j : Nat) (h : j ≤ n + k) : (word j).toNat = j := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply List.ext_getElem
  · simp only [argument, List.length_ofFn, List.length_append, size _ le_rfl,
      size n (by omega), size k (by omega)]
  intro i hi hj
  simp only [argument, List.length_ofFn, size _ le_rfl] at hi
  rw [List.getElem_append]
  split
  · simp [argument]
  · rename_i h
    simp only [argument, List.length_ofFn, size n (by omega)] at h ⊢
    simp only [List.getElem_ofFn]
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]

/-- Equal words give equal eight-byte slices. -/
theorem argument_word (h : readLE m a 8 = readLE s b 8) : argument m a 8#64 = argument s b 8#64 :=
  (SerializerWord.read64 (v := UInt64.ofBitVec (readLE s b 8)) h).trans
    (SerializerWord.read64 (v := UInt64.ofBitVec (readLE s b 8)) rfl).symm

/-- Four equal words give equal 32-byte slices. -/
theorem argument_words (h0 : readLE m a 8 = readLE s b 8)
    (h1 : readLE m (a + 8#64) 8 = readLE s (b + 8#64) 8)
    (h2 : readLE m (a + 16#64) 8 = readLE s (b + 16#64) 8)
    (h3 : readLE m (a + 24#64) 8 = readLE s (b + 24#64) 8) :
    argument m a 32#64 = argument s b 32#64 := by
  have split (m : Memory) (a : Word) : argument m a 32#64 = argument m a 8#64 ++
      (argument m (a + 8#64) 8#64 ++ (argument m (a + 16#64) 8#64 ++
        argument m (a + 24#64) 8#64)) := by
    refine (argument_add m a 8 24 (by decide)).trans (congrArg _ ?_)
    refine (argument_add m (a + word 8) 8 16 (by decide)).trans (congrArg _ ?_)
    rw [BitVec.add_assoc]
    refine (argument_add m (a + (word 8 + word 8)) 8 8 (by decide)).trans ?_
    rw [BitVec.add_assoc]
    rfl
  rw [split, split, argument_word h0, argument_word h1, argument_word h2, argument_word h3]

/-- The four words read back in order. -/
theorem put32_words (m : Memory) (a w0 w1 w2 w3 : Word) :
    readLE (put32 m a w0 w1 w2 w3) a 8 = w0 ∧
    readLE (put32 m a w0 w1 w2 w3) (a + 8#64) 8 = w1 ∧
    readLE (put32 m a w0 w1 w2 w3) (a + 16#64) 8 = w2 ∧
    readLE (put32 m a w0 w1 w2 w3) (a + 24#64) 8 = w3 := by
  have zero (o : Word) (h : ∀ i : Fin 8, 8 ≤ (0 + BitVec.ofNat 64 i.val - o).toNat) :
      DisjointRead (a + o) 8 a 8 := by
    simpa using DisjointRead.atOffsets a (src := 0) h
  have off (o q : Word) (h : ∀ i : Fin 8, 8 ≤ (q + BitVec.ofNat 64 i.val - o).toNat) :
      DisjointRead (a + o) 8 (a + q) 8 := DisjointRead.atOffsets a h
  unfold put32
  refine ⟨?_, ?_, ?_, Scan.read_eight _ _ _⟩
  · rw [(zero 24#64 (by decide)).read_store, (zero 16#64 (by decide)).read_store,
      (zero 8#64 (by decide)).read_store, Scan.read_eight]
  · rw [(off 24#64 8#64 (by decide)).read_store, (off 16#64 8#64 (by decide)).read_store,
      Scan.read_eight]
  · rw [(off 24#64 16#64 (by decide)).read_store, Scan.read_eight]

/-- Copying four words copies the 32 bytes. -/
theorem put32_copy : argument (put32 m a (readLE s b 8) (readLE s (b + 8#64) 8)
    (readLE s (b + 16#64) 8) (readLE s (b + 24#64) 8)) a 32#64 = argument s b 32#64 :=
  have h := put32_words m a (readLE s b 8) (readLE s (b + 8#64) 8)
    (readLE s (b + 16#64) 8) (readLE s (b + 24#64) 8)
  argument_words h.1 h.2.1 h.2.2.1 h.2.2.2

/-- A 32-byte hash copied by words. -/
def fetch (m : Memory) (a b : Word) : Memory :=
  put32 m a (readLE m b 8) (readLE m (b + 8#64) 8) (readLE m (b + 16#64) 8)
    (readLE m (b + 24#64) 8)

/-- Four zero words are the zero hash. -/
theorem put32_zero : argument (put32 m a 0 0 0 0) a 32#64 = Script.Sighash.zeroHash := by
  have none (b : Word) (n : Nat) : readLE (fun _ => 0) b n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [readLE, ih]; simp
  have h := put32_words m a 0 0 0 0
  rw [argument_words (s := fun _ => 0) (b := 0) (h.1.trans (none _ _).symm)
    (h.2.1.trans (none _ _).symm) (h.2.2.1.trans (none _ _).symm) (h.2.2.2.trans (none _ _).symm)]
  decide

/-- The stores stay in the 32-byte destination. -/
theorem put32_changes (m : Memory) (a w0 w1 w2 w3 : Word) :
    Changes [(a, 32)] m (put32 m a w0 w1 w2 w3) := by
  have mem : (a, 32) ∈ [(a, 32)] := by simp
  unfold put32
  exact (((Changes.store (off := 0) mem (by decide) (by simp) _ _).trans
    (Changes.store (off := 8) mem (by decide) rfl _ _)).trans
    (Changes.store (off := 16) mem (by decide) rfl _ _)).trans
    (Changes.store (off := 24) mem (by decide) rfl _ _)

end BtcLean.Impl.ISA.Core.Bip143
