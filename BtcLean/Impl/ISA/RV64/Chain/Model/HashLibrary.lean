import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Grows
import BtcLean.Impl.ISA.Symbolic.Solve

/-!
  # A simple hash library

  The function reads the block header from memory and writes its hash.

  Checked claims:
  * `header_eq`: a header in memory has the value that the function reads.
  * `hashLibrary`: the simple library meets the contracts of the hash
    functions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The hash at `a`. -/
def hashAt (m : Memory) (a : Word) : Hash256 :=
  ⟨(List.range 32).map fun i => UInt8.ofBitVec (m (a + BitVec.ofNat 64 i)), by simp⟩

/-- A number of four bytes. -/
def fourAt (m : Memory) (a : Word) : UInt32 := UInt32.ofNat (readLE m a 4).toNat

/-- The block header at `a`. -/
def headerAt (m : Memory) (a : Word) : BlockHeader where
  version := fourAt m a
  prevBlockHash := hashAt m (a + 4#64)
  merkleRoot := hashAt m (a + 36#64)
  time := UInt32.ofNat ((readLE m (a + 80#64) 8).toNat - epoch)
  bits := fourAt m (a + 96#64)
  nonce := fourAt m (a + 100#64)

/-- `DoubleHashRaw` writes the hash of the header that the closure at X10
knows. -/
def headerHash (s : State) : State :=
  ⟨s.regs 1, s.regs, fun x =>
    ((headerAt s.mem (readLE s.mem (s.regs 10 + 8#64) 8)).hash.bytes[
      (x - (s.regs 2 + 8#64)).toNat]?.map UInt8.toBitVec).getD (s.mem x)⟩

variable {G : Program} {S : Given} {m : Memory} {a : Word} {h : BlockHeader}

private theorem hash_eq {hash : Hash256} (text : Text G S a hash.bytes)
    (still : Still S.I S.start m) : hashAt m a = hash := by
  have size : hash.bytes.length = 32 := hash.length_val
  apply Subtype.ext
  refine List.ext_getElem (by simp [hash.length_val]) fun i lt lt' => ?_
  have lt'' : i < hash.bytes.length := lt'
  simp only [hashAt, List.getElem_map, List.getElem_range]
  rw [still _ (text.own _ (hits_offset lt'')), text.value i lt'']

private theorem four_eq {v : UInt32} {o : Word} (own : Within S.I (a, 104))
    (part : Part (o, 4) (a, 104)) (value : readLE S.start o 4 = BitVec.ofNat 64 v.toNat)
    (still : Still S.I S.start m) : fourAt m o = v := by
  have := v.toNat_lt
  rw [fourAt, read_still still own part, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact UInt32.ofNat_toNat

/-- A header in memory has the value that the function reads. -/
theorem header_eq (at_ : HeaderAt G S a h) (still : Still S.I S.start m) : headerAt m a = h := by
  have own := at_.own
  have small : h.time.toNat + epoch < 2 ^ 64 := by
    have := h.time.toNat_lt
    unfold epoch
    omega
  have seconds : readLE m (a + 80#64) 8 = BitVec.ofNat 64 (h.time.toNat + epoch) :=
    (read_still still own (by region)).trans at_.time
  rw [headerAt, four_eq own (by region) at_.version still, hash_eq at_.previous still,
    hash_eq at_.root still, seconds, four_eq own (by region) at_.bits still,
    four_eq own (by region) at_.nonce still, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.add_sub_cancel, UInt32.ofNat_toNat]

variable {serve : Word → State → State}

/-- The simple library meets the contracts of the hash functions. -/
theorem hashLibrary (at_ : serve 0x299510#64 = Model.headerHash) :
    HashLibrary (program serve) where
  headerHash S r m h ready _ _ head := by
    have eq := header_eq head ready.world.still
    have size : h.hash.bytes.length = 32 := h.hash.length_val
    have grows : Grows (r 2) [(r 2 + 8#64, 40)] 0x10000 m
        (Model.headerHash ⟨0x299510#64, r, m⟩).mem := by
      refine (Grows.stores (serve := serve) (S := S) (w := [(r 2 + 8#64, 40)]) (fun x off => ?_)
        ready.able fun _ mem => mem).le (Nat.zero_le _)
      have far : 40 ≤ (x - (r 2 + 8#64)).toNat := by
        by_contra! near
        exact outside_iff.mp off _ (.head _) near
      simp only [Model.headerHash, eq]
      rw [List.getElem?_eq_none (by omega), Option.map_none, Option.getD_none]
    refine leads_serve at_ grows.frozen (grows.returned rfl rfl fun i lt => ?_)
    have at_ : r 2 + 8#64 + BitVec.ofNat 64 i - (r 2 + 8#64) = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm (r 2 + 8#64), BitVec.add_sub_cancel]
    simp only [Model.headerHash, eq, at_]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.getElem?_eq_getElem lt,
      Option.map_some, Option.getD_some]

end BtcLean.Impl.ISA.RV64.Chain.Model
