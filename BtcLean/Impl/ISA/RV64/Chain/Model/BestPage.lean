import BtcLean.Impl.ISA.RV64.Chain.Model.ReorgPage

/-!
  # The page with two chains and a new block

  The page has the objects of `reorgBytes`. Behind them is the btcutil.Block of the block `z`,
  which has the address of the message and the hash. The message starts with the version and
  the hash of the block before it.

  Checked claims:
  * `Holds.best`: the bytes of the page have the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

/-- The btcutil.Block and the start of its message. -/
def blockHeadBytes (h : BlockHeader) : List (BitVec 8) :=
  le 8 0x0f001558 ++ (le 8 0 ++ (h.hash.bytes.map UInt8.toBitVec ++ (le 4 h.version.toNat ++
    h.prevBlockHash.bytes.map UInt8.toBitVec)))

/-- The page at the address 0x0f001000. -/
def bestBytes (c : TwoChains) : List (BitVec 8) := reorgBytes c ++ blockHeadBytes c.z

/-- A hash has 32 bytes. -/
private theorem hash_size (h : Hash256) : (h.bytes.map UInt8.toBitVec).length = 32 := by
  rw [List.length_map]
  exact h.2

/-- Its size. -/
theorem bestBytes_length (c : TwoChains) : (bestBytes c).length = 1404 := by
  simp only [bestBytes, blockHeadBytes, List.length_append, reorgBytes_length, le_length,
    hash_size]

/-- The parts that no function changes. -/
def bestInputs : List (Word × Nat) :=
  (0x0f001420#64, 16) :: (0x0f0014b0#64, 16) :: (0x0f001528#64, 8) ::
    (0x0f001538#64, 32) :: (0x0f00155c#64, 32) :: reorgInputs

variable {S : Given} {m : Memory} {c : TwoChains}
  {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

/-- The page has the block. -/
theorem Holds.best (S : Given) (at_ : Holds ⟨fun _ => True, m⟩ 0x0f001000 (bestBytes c)) :
    readLE m 0x0f001528#64 8 = 0x0f001558#64 ∧
      Text (program serve) (S.keep m bestInputs) 0x0f001538#64 c.z.hash.bytes ∧
      Text (program serve) (S.keep m bestInputs) 0x0f00155c#64 c.z.prevBlockHash.bytes := by
  have one := at_.right
  have two := one.right.right
  have three := two.right.right
  simp only [reorgBytes_length, le_length, hash_size, Nat.reduceAdd] at one two three
  exact ⟨one.left.number (by decide) (by decide),
    (two.left.keep (by rw [hash_size]; simp [bestInputs])).map,
    (three.keep (by rw [hash_size]; simp [bestInputs])).map⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
