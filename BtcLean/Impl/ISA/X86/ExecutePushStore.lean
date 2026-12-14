import BtcLean.Impl.ISA.X86.ExecutePushRoom
import BtcLean.Impl.ISA.StackPush

/-!
  # The x86-64 stack writes for an arbitrary data push

  The handler computes three times the new depth and uses that
  scaled index to address the first free stack slot. The length
  and capacity stores precede the write-barrier test.

  Checked claims:
  * With the barrier off, the four stores implement StackPush.write
    at the original depth and reach the nil-error epilogue.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main ptr len capacity : Word} {d slots : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem shifted (d : Nat) :
    (word (d + 1) + (word (d + 1) <<< 1)) <<< 3 = word (24 * d) + 24 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change (word (d + 1) + word (d + 1) * 2) * 8 = word (24 * d) + 24
  have scale (x : Word) : x + x * 2 = x * 3 := by
    rw [show (3 : Word) = 1 + 2 from rfl, BitVec.mul_add, show x * 1 = x from BitVec.mul_one x]
  rw [scale, BitVec.mul_assoc, word, word, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_mul,
    BitVec.mul_comm (BitVec.ofNat 64 d)]
  rfl

private theorem address (main delta : Word) (d : Nat) :
    main + (((word (d + 1) + ((word (d + 1) <<< 1) + 0)) <<< 3) + delta) =
      StackPush.slot main d + (24 + delta) := by
  have addZero (x : Word) : x + 0 = x := BitVec.add_zero x
  simp only [addZero, shifted, StackPush.slot, BitVec.add_assoc]

/-- With a free item and the write barrier off, the handler stores
the new depth and publishes the payload length, capacity and pointer
in exactly that order. -/
theorem pushSlice (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (safe : DisjointRead vm 440 btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (slot : DisjointRead (StackPush.slot main d) 24
      btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable vm 440) (items : UserSpan p.writable (StackPush.slot main d) 24)
    (engineFlag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (engine : r 0 = vm) (array : r 8 = main) (depth : r 3 = word (d + 1))
    (data : r 1 = ptr) (size : r 7 = len) (cap : r 6 = capacity) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 370, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase + 422 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = StackPush.write m vm main d ptr len capacity) := by
  x86_block mapped
  simp only [zeroAdd, engine, depth]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have image := mapped.afterStore 8 (word (d + 1)) (safe.storeField 296 8 (by decide))
  x86_block image
  simp only [zeroAdd, depth, array, size, address, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 8 8 (by decide), ?_⟩
  have mid := image.afterStore 8 len (slot.storeField 8 8 (by decide))
  x86_block mid
  simp only [zeroAdd, array, cap, address, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 16 8 (by decide), ?_⟩
  have last := mid.afterStore 8 capacity (slot.storeField 16 8 (by decide))
  x86_block last
  refine ⟨barrier, ?_⟩
  erw [(slotFlag.storeField 16 8 (by decide)).read_store,
    (slotFlag.storeField 8 8 (by decide)).read_store,
    (engineFlag.storeField 296 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block last
  simp only [zeroAdd, array, data, address, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨items.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
