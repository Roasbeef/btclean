import BtcLean.Impl.ISA.X86.EngineWitnessSigningTableFrame

/-!
  # The live digest and driver after assertion

  Checked claims:
  * The table is fresh above the digest, and the response leaves
    the entire initialized object and earlier signing frame intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The table begins after the digest and occupies a separate 32-byte
writable allocation. The original stack link is disjoint from it. -/
theorem writerSpace :
    hashPtr.toNat + 120 ≤ writerPtr.toNat ∧
    Allocated (hashAccess permissions) (bufferKeep driverSP writerPtr) driverSP writerPtr 32 :=
  ⟨by decide, ⟨by decide, readable (by decide),
    interval (by decide) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)⟩,
    interval (by decide) (fun _ lo hi =>
      ⟨hi.trans_le (by decide),
        .inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩⟩),
    by decide, separate (by decide) (by decide) (by decide)⟩

/-- The whole initialized digest lies strictly outside the caller
spills, lower stack and new writer table. -/
theorem WriterFrame.digest (frame : WriterFrame m heap) (init : HashInitial m hashPtr) :
    HashInitial heap hashPtr := by
  have bound := writerSpace.1
  have fits : hashPtr.toNat + 120 ≤ 2 ^ 64 := by decide
  have stack : (driverSP + 24).toNat ≤ hashPtr.toNat := by decide
  have read (off k : Nat) (fit : off + k ≤ 120) :
      readLE heap (hashPtr + word off) k = readLE m (hashPtr + word off) k := by
    have pos : (hashPtr + word off).toNat = hashPtr.toNat + off := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    exact frame.read (by omega) (by omega)
  constructor
  · intro j
    rw [read _ _ (by omega)]
    exact init.1 j
  intro j lo hi
  have eq := read j 1 hi
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte, init.2 j lo hi] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The stack and table fit within the original driver frame
extended by the table and the gap after the digest. -/
theorem WriterFrame.widen (frame : WriterFrame m heap) : HashFrame m heap 160 := by
  intro a n stack gap
  exact frame a n (stack.storeField 0 _ (by omega)) (gap.storeField 128 32 le_rfl)

/-- A caller that had allocated only the digest may also track
the new writer table in a single 160-byte extent. -/
theorem HashFrame.table (orig : HashFrame m heap 120) (after : WriterFrame heap y.mem) :
    HashFrame m y.mem 160 := by
  intro a n stack gap
  rw [after.widen a n stack gap]
  exact orig a n stack (gap.storeField 0 120 (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
