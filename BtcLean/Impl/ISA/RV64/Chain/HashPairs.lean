import BtcLean.Impl.BitcoinCore.Merkle
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # Hashing the pairs of a merkle level in Core on RV64

  A level of the merkle tree is a row of 32-byte hashes. `SHA256D64` hashes
  every pair of neighbours twice with SHA-256 and writes the results to the
  start of the same row. Its code stays outside the proof. This contract gives
  the caller's duties and the effect.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_hashPairs`: a call turns a row with an even number of hashes into
    the next level.
  * `pairs_folded`: the hashes of the pairs are the next level.
  * `foldLevel_even`, `foldLevel_odd`: Core first repeats the last hash of a
    row with an odd number of hashes. The next level is the same.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (AbiEntry heapScratch)
open CoreSha (Back)
open Wide

/-- Linked address of SHA256D64. -/
def coreRV64HashPairsBase : Word := 0x66eecc

/-- The `n` bytes at `a`. -/
def bytesAt (m : Memory) (a : Word) (n : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n => UInt8.ofBitVec (m (a + word i.val))

/-- The contract. A0 and A1 are the row, and A2 is the number of pairs. The
hash of pair `i` replaces the bytes from `32 * i` on. -/
def pairLibrary (p : Permissions) : Library where
  ready s := s.pc = coreRV64HashPairsBase ∧ AbiEntry p 4096 s ∧ s.regs 11 = s.regs 10 ∧
    64 * (s.regs 12).toNat < 2 ^ 64 ∧
    Span p.readable (s.regs 10) (64 * (s.regs 12).toNat) ∧
    Span p.writable (s.regs 10) (64 * (s.regs 12).toNat) ∧
    DisjointRead (s.regs 2 - 4096) 4096 (s.regs 10) (64 * (s.regs 12).toNat)
  reply s t := Back s t ∧
    Changes ((s.regs 10, 32 * (s.regs 12).toNat) :: heapScratch s) s.mem t.mem ∧
    ∀ i < (s.regs 12).toNat, bytesAt t.mem (s.regs 10 + word (32 * i)) 32 =
      Sha256.sha256d (bytesAt s.mem (s.regs 10 + word (64 * i)) 64)

/-- Every admitted call has a reply. -/
theorem pairLibrary_live (p : Permissions) (s : State) (h : (pairLibrary p).ready s) :
    ∃ t, (pairLibrary p).reply s t := by
  obtain ⟨_, _, _, small, _⟩ := h
  let out (i : Nat) : List UInt8 := Sha256.sha256d (bytesAt s.mem (s.regs 10 + word (64 * i)) 64)
  let mem : Memory := fun x =>
    let o := (x - s.regs 10).toNat
    if o < 32 * (s.regs 12).toNat then ((out (o / 32))[o % 32]?.getD 0).toBitVec else s.mem x
  refine ⟨⟨s.regs 1, s.regs, mem⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun x gap => ?_, fun i lt => ?_⟩
  · exact ite_eq_right (Nat.not_lt.mpr (gap _ (.head _)))
  · have len : (out i).length = 32 := Sha256.sha256d_length _
    refine List.ext_getElem (by rw [bytesAt, List.length_ofFn, len]) fun j lt' _ => ?_
    rw [bytesAt, List.length_ofFn] at lt'
    have at_ : (s.regs 10 + word (32 * i) + word j - s.regs 10).toNat = 32 * i + j := by
      rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, word, word, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [bytesAt, List.getElem_ofFn, mem, at_, show 32 * i + j < 32 * (s.regs 12).toNat by
      omega, ite_true, show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

/-- A row of hashes in memory. -/
def Hashes (b : Word) (xs : List Hash256) (m : Memory) : Prop :=
  ∀ i, ∀ lt : i < xs.length, Spells (b + word (32 * i)) xs[i].bytes m

variable {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word} {al : Nat}
  {b : Word} {xs : List Hash256}

/-- The bytes at an address that spells a hash. -/
theorem bytesAt_spells {bytes : List UInt8} (h : Spells b bytes m) :
    bytesAt m b bytes.length = bytes := by
  refine List.ext_getElem (by rw [bytesAt, List.length_ofFn]) fun i _ lt => ?_
  simp only [bytesAt, List.getElem_ofFn, h i lt]

/-- An address spells the bytes that it holds. -/
theorem spells_of_bytesAt {bytes : List UInt8} (h : bytesAt m b bytes.length = bytes) :
    Spells b bytes m := fun i lt => by
  have := congrArg (·[i]?) h
  simp only [bytesAt, List.getElem?_ofFn, lt, dite_true, List.getElem?_eq_getElem,
    Option.some.injEq] at this
  exact congrArg UInt8.toBitVec this

/-- The entry `i` of the next level belongs to the pair `i`. -/
theorem foldLevel_even : ∀ {xs : List Hash256} {k : Nat} (_ : xs.length = 2 * k) (i : Nat)
    (lt : i < k), (foldLevel xs)[i]? = some (combine (xs[2 * i]'(by omega))
      (xs[2 * i + 1]'(by omega)))
  | [], k, size, i, lt => by simp at size; omega
  | [_], k, size, i, lt => by simp at size; omega
  | x :: y :: rest, k, size, 0, lt => by simp [foldLevel]
  | x :: y :: rest, k + 1, size, i + 1, lt => by
    have size' : rest.length = 2 * k := by simp at size; omega
    rw [foldLevel, List.getElem?_cons_succ, foldLevel_even size' i (by omega)]
    simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getElem_cons_succ]

/-- Repeating the last hash of an odd row does not change the next level. -/
theorem foldLevel_odd : ∀ {xs : List Hash256} (_ : xs.length % 2 = 1) (some : xs ≠ []),
    foldLevel (xs ++ [xs.getLast some]) = foldLevel xs
  | [], odd, _ => by simp at odd
  | [x], _, _ => rfl
  | x :: y :: rest, odd, _ => by
    have odd' : rest.length % 2 = 1 := by simp at odd; omega
    have some' : rest ≠ [] := by rintro rfl; simp at odd'
    rw [List.getLast_cons (by simp), List.getLast_cons some', List.cons_append, List.cons_append,
      foldLevel, foldLevel, foldLevel_odd odd' some']

/-- Two neighbours in a row are the 64 bytes that a pair hashes. -/
private theorem pair_bytes {i : Nat} (row : Hashes b xs m) (lt : 2 * i + 1 < xs.length) :
    bytesAt m (b + word (64 * i)) 64 = xs[2 * i].bytes ++ xs[2 * i + 1].bytes := by
  have size (h : Hash256) : h.bytes.length = 32 := h.length_val
  have one := row (2 * i) (by omega)
  have two := row (2 * i + 1) lt
  have all : (xs[2 * i].bytes ++ xs[2 * i + 1].bytes).length = 64 := by
    rw [List.length_append, size, size]
  have : Spells (b + word (64 * i)) (xs[2 * i].bytes ++ xs[2 * i + 1].bytes) m := fun j lt' => by
    rw [List.getElem_append]
    split
    · rename_i low
      rw [← one j low, show 32 * (2 * i) = 64 * i by omega]
    · rename_i high
      rw [size] at high
      rw [all] at lt'
      have := two (j - 32) (by rw [size]; omega)
      simp only [size]
      rw [← this, BitVec.add_assoc, BitVec.add_assoc, word, word, word, word, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, show 64 * i + j = 32 * (2 * i + 1) + (j - 32) by omega]
  have := bytesAt_spells this
  rwa [all] at this

/-- The hashes of the pairs are the next level. -/
theorem pairs_folded {k : Nat} (row : Hashes b xs m) (size : xs.length = 2 * k)
    (hashed : ∀ i < k, bytesAt heap (b + word (32 * i)) 32 =
      Sha256.sha256d (bytesAt m (b + word (64 * i)) 64)) : Hashes b (foldLevel xs) heap := by
  intro i lt
  have lt' : i < k := by
    rw [foldLevel_length, size] at lt
    omega
  have entry := foldLevel_even size i lt'
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at entry
  refine spells_of_bytesAt ?_
  rw [show (foldLevel xs)[i].bytes.length = 32 from (foldLevel xs)[i].length_val, hashed i lt',
    pair_bytes row (by omega), entry]
  rfl

/-- A call of `SHA256D64` on a whole row. -/
theorem leads_hashPairs {k : Nat} (cover : lib.Covers (pairLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (same : r 11 = r 10)
    (count : r 12 = BitVec.ofNat 64 k) (small : 64 * k < 2 ^ 64)
    (own : Owned p.readable p.writable al (r 10, 64 * k))
    (gap : Apart (r 2 - 4096#64, 4096) (r 10, 64 * k)) (row : Hashes (r 10) xs m)
    (size : xs.length = 2 * k) :
    Leads p lib ⟨6745804#64, r, m⟩ (Returned ⟨6745804#64, r, m⟩
      [(r 10, 32 * k), (r 2 - 4096#64, 4096)]
      fun _ heap => Hashes (r 10) (foldLevel xs) heap) := by
  have count' : (r 12).toNat = k := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨6745804#64, r, m⟩ ⟨rfl, abi_entry link stack _, same, by
    simp only [count']
    exact ⟨small, own.read, own.write, gap.reads⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, hashed⟩ := allowed t reply
  simp only [count'] at changes hashed
  exact ⟨back, changes, pairs_folded row size hashed⟩

end BtcLean.Impl.ISA.RV64.Chain
