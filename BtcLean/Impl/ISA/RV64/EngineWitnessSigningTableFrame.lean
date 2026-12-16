import BtcLean.Impl.ISA.RV64.EngineWitnessSigningTableGrant

/-!
  # The writer service and its callers

  Checked claims:
  * The writer service touches only private scratch, two spills and its table.
  * The earlier digest and both saved links survive separately.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The driver reserves bytes through its saved closure. Its heap interval
runs from the initialized digest through the end of the dynamic table. -/
def TableFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 (driverSP.toNat - 0x7000 + 152) a n →
    DisjointRead hashPtr 160 a n → readLE heap a n = readLE m a n

/-- Every installed instruction or type word in the earlier live
regions remains outside both reserved ranges. -/
theorem TableFrame.kept (held : TableFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n access safe
  refine held x n (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ hashPtr.toNat := by decide
  have size : hashPtr.toNat + 160 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- Outside the specific two caller spills and the runtime's own stack
and method table, every previous read retains its exact value. -/
theorem TableGrant.read (grant : TableGrant scratch d e) (state : HashState x d)
    {a : Word} {n : Nat}
    (low : DisjointRead 0x7000 (driverSP.toNat - 0x7000) a n)
    (spills : DisjointRead (driverSP + 8) 16 a n)
    (tab : DisjointRead writerPtr 32 a n) : readLE e.mem a n = readLE d.mem a n := by
  rw [grant.mem]
  exact writerMemory_frame (by rw [state.caller.1]; exact low)
    (by rw [state.caller.1]; exact spills) tab

/-- The response obeys the combined driver bounds even before
accounting for the earlier Reset. -/
theorem TableGrant.touched (grant : TableGrant scratch d e) (state : HashState x d) :
    TableFrame d.mem e.mem := by
  intro a n lower heap
  exact grant.read state (lower.storeField 0 _ (by omega))
    (lower.storeField (driverSP.toNat - 0x7000 + 8) 16 (by decide))
    (heap.storeField 128 32 (by decide))

/-- All changes since driver entry lie in the driver and digest intervals. -/
theorem TableGrant.frame (grant : TableGrant scratch d e) (state : HashState x d) :
    TableFrame x.mem e.mem := by
  intro a n lower heap
  refine (grant.touched state a n lower heap).trans ?_
  exact state.frame _ _ lower (heap.storeField 0 120 (by decide))

/-- The word spills and fresh table preserve the eight initial words
and all 88 trailing bytes in the allocated SHA receiver. -/
theorem TableGrant.initial (grant : TableGrant scratch d e) (state : HashState x d)
    (initial : HashInitial d.mem hashPtr) : HashInitial e.mem hashPtr := by
  have low : DisjointRead 0x7000 (driverSP.toNat - 0x7000) hashPtr 120 :=
    separate (by decide) (by decide) (by decide)
  have spills : DisjointRead (driverSP + 8) 16 hashPtr 120 :=
    separate (by decide) (by decide) (by decide)
  have tab : DisjointRead writerPtr 32 hashPtr 120 :=
    separate (by decide) (by decide) (by decide)
  have atSlot (j n : Nat) (fit : j + n ≤ 120) :=
    grant.read state (low.field j n fit) (spills.field j n fit) (tab.field j n fit)
  constructor
  · intro j
    rw [atSlot _ _ (by omega)]
    exact initial.1 j
  intro j lo hi
  have eq := atSlot j 1 (by omega)
  rw [readByte, readByte] at eq
  have same : e.mem (hashPtr + word j) = d.mem (hashPtr + word j) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  exact same.trans (initial.2 j lo hi)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
