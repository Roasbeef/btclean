import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashGrant

/-!
  # The hash allocation and its caller

  Checked claims:
  * The complete stack update ends below the working transaction.
  * The fresh object is disjoint from the earlier result and all
    four separate transaction allocations.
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

/-- The driver may use the stack through its saved closure and the
indicated number of bytes starting at the next fresh heap address. -/
def HashFrame (m heap : Memory) (extent : Nat) : Prop :=
  ∀ a k, DisjointRead 0x7000 (shaScratch driverSP + 160) a k →
    DisjointRead hashPtr extent a k → readLE heap a k = readLE m a k

/-- The allocator and prologue together can use the stack through
the saved closure, and exactly 120 fresh bytes in the heap. -/
theorem HashGrant.frame (req : HashRequest x k) (grant : HashGrant scratch k g) :
    HashFrame x.mem g.mem 120 := by
  intro a n below record
  have stack : DisjointRead 0x7000 (shaScratch driverSP) a n :=
    below.storeField 0 _ (by omega)
  have update : DisjointRead driverSP 160 a n :=
    below.storeField (shaScratch driverSP) 160 le_rfl
  rw [grant.mem, LegacyBuffer.clear_frame _ _ _ _ _ record,
    clobber_frame _ _ _ _ _ stack, req.mem]
  exact driverStack_frame _ _ _ update

/-- The signing header, its closure and every earlier heap object
above the private stack survive the driver footprint. -/
theorem HashFrame.read {addr : Word} {len : Nat} (frame : HashFrame m heap n)
    (fits : hashPtr.toNat + n ≤ 2 ^ 64)
    (lo : (signingSP + 48).toNat ≤ addr.toNat)
    (hi : addr.toNat + len ≤ hashPtr.toNat) : readLE heap addr len = readLE m addr len := by
  have base : (0x7000 : Word).toNat + (shaScratch driverSP + 160) = (signingSP + 48).toNat :=
    by decide
  exact frame _ _ (separate (by decide) (by omega) (.inl (by omega)))
    (separate fits (by omega) (.inr hi))

/-- The current driver footprint preserves all installed resources
outside the live constructor frame. -/
theorem HashFrame.kept (frame : HashFrame m heap n) (fits : hashPtr.toNat + n ≤ 2 ^ 64) :
    Core.Heap.Preserved live old 296 m heap := by
  intro a k access safe
  refine frame a k (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have low := (access.2 j hj).1
  have upper : 0x4000000 ≤ hashPtr.toNat := by decide
  rw [BitVec.toNat_sub]
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
