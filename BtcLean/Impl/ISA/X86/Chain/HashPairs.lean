import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # Hashing the pairs of a merkle level in Core on x86-64

  `SHA256D64` hashes every pair of neighbours in a row twice with SHA-256 and writes the results
  to the start of the same row. Its code stays outside the proof. This contract gives the
  caller's duties and the effect.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_hashPairs`: a call turns a row with an even number of hashes into the next level.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Hashes bytesAt pairs_folded)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Back)
open Wide

/-- Linked address of SHA256D64. -/
def coreAMD64HashPairsBase : Word := 0x84bcb0

/-- The contract. RDI and RSI are the row, and RDX is the number of pairs. The hash of pair `i`
replaces the bytes from `32 * i` on. -/
def pairLibrary (p : Permissions) : Library where
  ready s := s.pc = coreAMD64HashPairsBase ∧ SysVEntry p 4096 s ∧ s.regs 6 = s.regs 7 ∧
    64 * (s.regs 2).toNat < 2 ^ 64 ∧
    UserSpan p.readable (s.regs 7) (64 * (s.regs 2).toNat) ∧
    UserSpan p.writable (s.regs 7) (64 * (s.regs 2).toNat) ∧
    DisjointRead (s.regs 4 - 4096) 4104 (s.regs 7) (64 * (s.regs 2).toNat)
  reply s t := Back s t ∧
    Changes [(s.regs 7, 32 * (s.regs 2).toNat), (s.regs 4 - 4096, 4096)] s.mem t.mem ∧
    ∀ i < (s.regs 2).toNat, bytesAt t.mem (s.regs 7 + word (32 * i)) 32 =
      Sha256.sha256d (bytesAt s.mem (s.regs 7 + word (64 * i)) 64)

/-- Every admitted call has a reply. -/
theorem pairLibrary_live (p : Permissions) (s : State) (h : (pairLibrary p).ready s) :
    ∃ t, (pairLibrary p).reply s t := by
  obtain ⟨_, _, _, small, _⟩ := h
  let out (i : Nat) : List UInt8 := Sha256.sha256d (bytesAt s.mem (s.regs 7 + word (64 * i)) 64)
  let mem : Memory := fun x =>
    let o := (x - s.regs 7).toNat
    if o < 32 * (s.regs 2).toNat then ((out (o / 32))[o % 32]?.getD 0).toBitVec else s.mem x
  refine ⟨{ pc := readLE s.mem (s.regs 4) 8
            regs := fun j => if j = 4 then s.regs 4 + 8 else if j = dfSlot then 0 else s.regs j
            flags := s.flags
            mem := mem
            fsBase := s.fsBase }, ⟨rfl, rfl, ?_, rfl, ?_⟩, fun x gap => ?_, fun i lt => ?_⟩
  · intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]
  · exact ite_eq_right (Nat.not_lt.mpr (gap _ (.head _)))
  · have len : (out i).length = 32 := Sha256.sha256d_length _
    refine List.ext_getElem (by rw [bytesAt, List.length_ofFn, len]) fun j lt' _ => ?_
    rw [bytesAt, List.length_ofFn] at lt'
    have at_ : (s.regs 7 + word (32 * i) + word j - s.regs 7).toNat = 32 * i + j := by
      rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, word, word, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [bytesAt, List.getElem_ofFn, mem, at_, show 32 * i + j < 32 * (s.regs 2).toNat by
      omega, ite_true, show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {al : Nat} {xs : List Hash256}

/-- A call of `SHA256D64` on a whole row. -/
theorem leads_hashPairs {k : Nat} (cover : lib.Covers (pairLibrary p))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (same : r 6 = r 7) (count : r 2 = BitVec.ofNat 64 k)
    (small : 64 * k < 2 ^ 64) (own : Owned (reads p) (writes p) al (r 7, 64 * k))
    (gap : Apart (r 4 - 4096#64, 4104) (r 7, 64 * k)) (row : Hashes (r 7) xs m)
    (size : xs.length = 2 * k) :
    Leads p lib ⟨8699056#64, r, f, m, fs⟩ (Returned saved ⟨8699056#64, r, f, m, fs⟩
      [(r 7, 32 * k), (r 4 - 4096#64, 4096)]
      fun _ heap => Hashes (r 7) (foldLevel xs) heap) := by
  have count' : (r 2).toNat = k := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  obtain ⟨ready, live, allowed⟩ := cover ⟨8699056#64, r, f, m, fs⟩ ⟨rfl, by
      refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
      omega, same, by
      simp only [count']
      exact ⟨small, own.read, own.write, gap.reads⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, hashed⟩ := allowed t reply
  simp only [count'] at changes hashed
  exact .of back changes (pairs_folded row size hashed)

end BtcLean.Impl.ISA.X86.Chain
