import BtcLean.Impl.ISA.RV64.GetOp
import BtcLean.Impl.ISA.RV64.StackSpill

/-!
  # Checked entry for Core's RV64 opcode reader

  The reader keeps the relocated guard pointer in s2. Each caller
  save occupies an aligned word above 24 bytes of scratch space.

  Checked claims:
  * The checked prologue establishes the existing reader entry state.
  * The guard load and each of the ten stores have the required access.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed read_eight)

set_option maxRecDepth 8192

variable {base p : Word} {r : Nat → Word} {m : Memory} {bytes : List UInt8}
  {perm : Permissions}

local macro "saveChecked " image:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resumeSpill $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     rv_block current 40))

set_option maxHeartbeats 1400000 in
-- The prologue saves the guard and nine registers before entering the parser.
/-- The reader saves the caller and the live guard with all accesses checked. -/
theorem checkedEnter (entry : (area r).Entry 112 base coreRV64GetOp m p (r 11) bytes)
    (got : DisjointRead (area r).sp 112 (base + 0x6b153e) 8)
    (guard : (area r).Clear 112 (guardAddress base m) 8)
    (cell : DataAccess perm.readable (base + 0x6b153e#64) 8)
    (valid : DataAccess perm.readable (guardAddress base m) 8)
    (write : Span perm.writable (area r).sp 112) (aligned : (area r).sp.toNat % 8 = 0)
    (ex : TextAccess perm base coreRV64GetOp.size) :
    CheckedArrives perm ⟨base, r, m⟩ (Entered base r m) := by
  have hm := entry.2.2.2.2.1
  have text := entry.2.2.2.1.1
  let sp := (area r).sp
  let first := store64 m (sp + 80) (r 18)
  have pointer : readLE first (base + 0x6b153e#64) 8 = guardAddress base m :=
    (got.storeField 80 8 (by decide)).read_store m _
  have copy : readLE first (guardAddress base m) 8 = readLE m (guardAddress base m) 8 :=
    (guard.1.storeField 80 8 (by decide)).read_store m _
  have stack : r 2 + (-112) = sp := rfl
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  conv => arg 2; arg 1; rw [← BitVec.add_zero base]
  rv_block hm
  rw [← BitVec.add_assoc (r 2), stack]
  saveChecked hm text write aligned
  dsimp only [first] at pointer copy
  simp only [BitVec.reduceAdd]
  refine ⟨cell, ?_⟩
  rw [pointer]
  refine ⟨valid, ?_⟩
  rw [copy]
  iterate 9 saveChecked hm text write aligned
  exact ⟨_, .refl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.GetOp
