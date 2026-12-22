import BtcLean.Impl.ISA.X86.VerifyNullShaInput

/-!
  # The occupied null vector across the two hash workspaces

  The hash routines can modify their own state and private scratch.
  The digest destination has its own interval.

  Checked claims:
  * Both services preserve the original null slot and the two key objects.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

variable {array fresh : Word} {items : Items} {count : Nat}

/-- The three items and the pending output survive both SHA services. -/
structure NullLive (hash key : List UInt8) (array fresh : Word)
    (m : Memory) : Prop where
  /-- All six hash images survive both SHA responses. -/
  text : HashText m
  /-- The interpreter's linked bytes are present. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m
  /-- The constructor can read its aligned initial vector. -/
  constants : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV m
  /-- The stack holds the signature, key and independent copy. -/
  stack : ItemStack permissions live m sp array 4
    [(0, []), (keySlot, key), (fresh, key)]
  /-- The result vector still owns its twenty bytes. -/
  space : StackCopy.DataAllocation (Core.StackItems.withRegion
    (withItems live [(0, []), (keySlot, key), (fresh, key)]) array 96)
    permissions (reader 20) 20
  /-- The result vector retains all three pointers. -/
  result : Core.Output.Header m (sp + 960#64) (reader 20) (reader 20 + 20)
    (reader 20 + 20)
  /-- SHA-256 has left the final digest destination alone. -/
  bytes : ∀ i : Nat, i < 20 → m (reader 20 + word i) = 0
  /-- The script still has its 23-byte suffix. -/
  rest : Core.ScriptRange m (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The remaining heap and loader state survive both services. -/
  supply : Supply m 3

/-- SHA's legal writes preserve all slots including the occupied null vector. -/
theorem nullShaStack (effects : ShaEffects m heap)
    (before : ItemStack permissions live m sp array count items) :
    ItemStack permissions live heap sp array count items := by
  apply before.after
  · apply before.header.after
    intro i hi
    apply effects
    all_goals
      refine DisjointRead.field (base := sp + 1984#64) (n := 24) ?_ i 8 hi
      exact separate (by decide) (by decide) (by decide)
  intro a n gap
  exact effects _ _ (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
    (gap _ _ (held (by decide)))

/-- RIPEMD's digest write and scratch leave the separate stack contents unchanged. -/
theorem nullRipemdStack (effects : RipemdEffects m heap)
    (before : ItemStack permissions live m sp array count items)
    (space : StackCopy.DataAllocation
      (Core.StackItems.withRegion (withItems live items) array (24 * count))
      permissions (reader 20) 20) :
    ItemStack permissions live heap sp array count items := by
  obtain ⟨content, owned, storage⟩ := before.storage
  refine ⟨before.nonempty, before.fits, before.header.after ?_, content.after
    (Core.StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, storage⟩
  · intro i hi
    apply effects
    all_goals
      refine DisjointRead.field (base := sp + 1984#64) (n := 24) ?_ i 8 hi
      exact separate (by decide) (by decide) (by decide)
  · have all := Core.StackItems.regionSpan (withItems live items) storage.2.1.1
    intro i n bound
    have room := bound.trans (Nat.mul_le_mul_left 24 before.fits)
    exact effects _ _ ((before.apart (held (by decide))).field i n room)
      ((before.apart (held (by decide))).field i n room)
      ((space.apart all).field i n room)
  intro a n item away
  exact effects _ _ (away _ _ (held (by decide))) (away _ _ (held (by decide)))
    (space.apart (item.mono fun _ h => .inl h))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
