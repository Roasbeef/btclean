import BtcLean.Impl.ISA.X86.EvalHashReady
import BtcLean.Impl.ISA.X86.VerifyUnlockHashRequest

/-!
  # The live x86-64 SHA input range

  R13 points at the last occupied slot. The context clear follows
  in the interpreter frame, while both the digest and the copied
  key occupy separate allocations outside that frame.

  Checked claims:
  * The checked fill preserves every occupied header and payload.
  * The copied top key is readable in its entirety and separate
    from both the result buffer and the caller's frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

open StackItems (withRegion withItems Owned Items)
open Eval.Hash (Ready outside)

variable {buf ptr array address fresh : Word} {count : Nat} {items : Items}
    {live : Word → Prop} {signature key : List UInt8}

/-- The allocation excludes the whole frame because it is
already protected at the allocator call. -/
theorem bufferAway
    (space : StackCopy.DataAllocation (withRegion (withItems live items) array count) p buf 20)
    {a : Word} {k : Nat} (span : Span live a k) : DisjointRead buf 20 a k :=
  space.apart (span.mono fun _ h => .inl (.inl h))

/-- The overlapping stores preserve the stack header in VerifyScript,
all occupied slots and all their payload bytes. -/
theorem MainStack.afterHashFill (stack : MainStack p live s.mem sp array count items)
    (ready : Ready p base sp buf s t) (liveAt : Span live sp 2640)
    (space : StackCopy.DataAllocation
      (withRegion (withItems live items) array (24 * count)) p buf 20) :
    MainStack p live t.mem sp array count items := by
  rw [ready.state]
  have temp := liveAt.field 960 24 (by decide)
  have below := DisjointRead.atOffsets sp
    (dst := 960#64) (src := 1984#64) (width := 24) (count := 24) (by decide)
  have slot := bufferAway space (liveAt.field 1984 24 (by decide))
  obtain ⟨content, owned, storage⟩ := stack.storage
  refine ⟨stack.nonempty, stack.fits, stack.header.after (fun i hi =>
    outside _ (below.field i 8 hi) (slot.field i 8 hi)), content.after
    (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, storage⟩
  · have arrayMem := StackItems.regionSpan (withItems live items) storage.2.1.1
    intro i k hk
    have fits := hk.trans (Nat.mul_le_mul_left 24 stack.fits)
    exact outside _ ((stack.apart temp).field i k fits)
      ((space.apart arrayMem).field i k fits)
  intro a k item avoid
  exact outside _ (avoid _ _ temp) (space.apart (item.mono fun _ h => .inl h))

/-- The exact top-slot address, its two bounds and readable source
bytes are independent of the digest and SHA workspace. -/
structure ShaInput (p : Permissions) (sp buf fresh : Word) (key : List UInt8) (t : State) :
    Prop where
  /-- The header is readable at the address selected by the machine. -/
  slot : UserSpan p.readable (t.regs 13) 24
  /-- The header records the exact copied key and its length. -/
  source : Output.Holds t.mem (t.regs 13) fresh (fresh + word key.length) key
  /-- Every input byte is readable in user mode. -/
  access : UserSpan p.readable fresh key.length
  /-- The end of the input is representable. -/
  fits : fresh.toNat + key.length < 2 ^ 64
  /-- The digest allocation is separate from the key. -/
  gap : DisjointRead buf 20 fresh key.length
  /-- The interpreter and caller frames are separate from the key. -/
  frame : DisjointRead sp 2640 fresh key.length

/-- R13 selects the copied key from the third slot. -/
theorem MainStack.shaInput
    (stack : MainStack p live t.mem sp array 4 [(ptr, signature), (address, key), (fresh, key)])
    (slot : t.regs 13 = array + 48)
    (during : Span live sp 2640)
    (space : StackCopy.DataAllocation
      (withRegion (withItems live [(ptr, signature), (address, key), (fresh, key)]) array 96)
      p buf 20) : ShaInput p sp buf fresh key t := by
  obtain ⟨contents, owned, slots⟩ := stack.storage
  have item := owned.tail.tail.head.2
  have source := owned.span (ptr := fresh) (bytes := key) (by simp)
  exact ⟨by rw [slot]; exact slots.1.2.1.field 48 24 (by decide),
    by rw [slot]; exact contents 2 (by simp), item.1.2.1, item.2.2.2.1,
    space.apart (source.mono fun _ h => .inl h),
    (item.apart (StackItems.prior _ during)).flip⟩

end BtcLean.Impl.ISA.X86.Verify
