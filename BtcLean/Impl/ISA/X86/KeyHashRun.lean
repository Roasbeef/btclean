import BtcLean.Impl.ISA.Spend.KeyHash
import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.KeyHashCode

/-!
  # payToPubKeyHashScript of btcd on x86-64

  This module joins the blocks of the function with its five runtime calls.

  Checked claims:
  * For a program of 20 bytes the function returns a new slice with the key
    hash script of the program and a nil error.
  * It changes only its spill slots, the unused stack and free heap memory.
-/

namespace BtcLean.Impl.ISA.X86.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code and the constants of the function and of its calls. Each call uses
at most `d` bytes of stack. -/
structure Tools (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The function. -/
  code : Linked p I start (here, btcdAMD64PayToPubKeyHashScript)
  /-- newobject. -/
  object : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- growslice. -/
  grow : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice)
  /-- memmove. -/
  move : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)
  /-- growsliceBuf. -/
  buffer : Linked p I start (btcdAMD64GrowSliceBufBase, btcdAMD64GrowSliceBuf)
  /-- moveSliceNoScan. -/
  copy : Linked p I start (btcdAMD64MoveSliceNoScanBase, btcdAMD64MoveSliceNoScan)
  /-- The type of the first object. -/
  header : Constant p I start (btcdAMD64Bytes3TypeBase, btcdAMD64Bytes3Type)
  /-- The type of a byte. -/
  byte : Constant p I start (btcdAMD64ByteTypeBase, btcdAMD64ByteType)
  /-- The contract of newobject. -/
  makes : ArrayRoutine p lib H (btcdAMD64Bytes3TypeBase, btcdAMD64Bytes3Type) 3 d
  /-- The contract of growslice. -/
  grows : GrowsHeader p lib H d
  /-- The contract of memmove. -/
  moves : Copies p lib H
  /-- The contract of growsliceBuf. -/
  buffers : GrowsBuffer p lib H d
  /-- The contract of moveSliceNoScan. -/
  copies : MovesSlice p lib H d

/-- The room that the function takes from the heap. -/
def payCost (H : GoHeap) : Nat := H.charge 3 + H.charge 24 + H.charge 32

/-- The return of the function. -/
def Paid (p : Permissions) (H : GoHeap) (digest : List UInt8) (s t : State) : Prop :=
  Back s t ∧ t.regs 3 = 25 ∧ t.regs 1 = 32 ∧ t.regs 7 = 0 ∧ New p H (t.regs 0) 32 s.mem t.mem ∧
    Stored (t.regs 0) (Script.payToPubKeyHashScript digest) t.mem ∧
    GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] (payCost H) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {d depth : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {digest : List UInt8}

/-- The function returns the key hash script. -/
theorem pay_run (tools : Tools p lib H d I start)
    (enter : GoEnter p H depth 32 here btcdAMD64PayToPubKeyHashScript I start s)
    (user : Canonical p) (deep : 144 + d ≤ depth) (r3 : s.regs 3 = 20)
    (length : digest.length = 20) (source : Source p H ⟨s.regs 4, depth, 32⟩ s.mem (s.regs 0) 20)
    (bytes : Stored (s.regs 0) digest s.mem) (room : payCost H ≤ H.room s.mem) :
    Served p lib (Paid p H digest s) s := by
  unfold payCost at room
  have held := enter.frame.held
  have fits : layout.top ≤ 136 + 32 := by decide
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 136) (rs := [])
    enter (by dsimp only; omega) (by decide)
  have source : Source p H ⟨sp, depth - 136, layout.top⟩ s.mem (s.regs 0) 20 := by
    subst down
    exact source.callee (k := 136) held (by dsimp only; omega) fits
  have some8 : 8 ≤ depth - 136 := by omega
  have deep' : 8 + d ≤ depth - 136 := by omega
  -- The object of three bytes.
  refine .block (enters b.kept tools.code user some8 run rfl r3) fun u ⟨m, k, at_, u0⟩ => ?_
  refine k.array tools.makes at_ tools.object deep' (by decide) tools.header u0 (by omega)
    (of_decide_eq_true rfl) (by decide) fun t run k own fresh => ?_
  -- The array of 24 bytes.
  refine .block (heads k tools.code user some8 run rfl own fresh.free)
    fun u ⟨m, k, at_, own, stored, u0, size, type⟩ => ?_
  refine grow_header tools.grows k at_ tools.grow deep' (by decide) tools.byte u0 size type
    (.owned own) (by omega) (of_decide_eq_true rfl) (by decide)
    fun t run k' t3 t1 new copied => ?_
  have new := new.before k.effect.grown
  have own := new.owned b.kept.frame
  have stored : Stored (t.regs 0) [0x76, 0xa9, 0x14] t.mem := fun i hi =>
    (copied i hi).trans (stored i hi)
  -- The program behind the opcodes.
  refine .block (moves k'.rebase tools.code user some8 run rfl t1)
    fun u ⟨m, k, at_, u0, u3, u1⟩ => ?_
  have stored : Stored (t.regs 0) [0x76, 0xa9, 0x14] m := fun i hi =>
    (k.same (.owned own) i (by simp at hi; omega)).trans (stored i hi)
  have own := own.after k.effect.grown
  have k := k'.join k
  have program : Stored (s.regs 0) digest m := fun i hi =>
    (k.same source i (by omega)).trans (bytes i hi)
  refine k.append tools.moves at_ tools.move some8 (by decide) own new.free stored u0 u3
    (by rw [u1, length]) (by rw [length]; decide) (by decide)
    (by rw [length]; exact k.source source)
    program fun t run k own stored => ?_
  -- The buffer in the frame.
  refine .block (buffers k tools.code user some8 run) fun u ⟨at_, u0, size, type, place⟩ => ?_
  have k := k.forget (l' := [(136, 8, _)]) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .tail _ (.tail _ (.head _))
  refine grow_buffer tools.buffers k at_ tools.buffer deep' (by decide) tools.byte u0 size type
    place (.owned own) (of_decide_eq_true rfl) (by decide) fun t run k t0 t3 t1 copied => ?_
  have stored : Stored (sp + word 88) ([0x76, 0xa9, 0x14] ++ digest) t.mem := fun i hi =>
    (copied i (by simp at hi; omega)).trans (stored i hi)
  -- The copy on the heap.
  refine .block (tails k tools.code user some8 run t0 t3 t1 stored (by simp [length]))
    fun u ⟨m, k, at_, stored, args⟩ => ?_
  refine move_slice tools.copies k at_ tools.copy deep' (by decide) args (by omega)
    (of_decide_eq_true rfl) (by decide) fun t run k' t3 t1 new copied => ?_
  have new := new.before k.effect.grown
  refine .block (leaves k' tools.code user enter.canonical run)
    fun u ⟨run, u0, u3, u1, u7, same⟩ => .done ?_
  rw [← same] at k' new copied
  rw [← u0] at new copied
  have ⟨back, effect⟩ := close (b.turn k') run
  refine ⟨back, u3.trans t3, u1.trans t1, u7, new, fun i hi => ?_,
    effect.weaken (by unfold payCost; omega)⟩
  have shape : Script.payToPubKeyHashScript digest =
      [0x76, 0xa9, 0x14] ++ digest ++ [0x88, 0xac] := by rw [Spend.keyHashEncoding length]; simp
  have hi' : i < 25 := by rw [shape] at hi; simpa [length] using hi
  rw [copied i hi']
  simp only [shape]
  exact stored i (by rwa [shape] at hi)

end BtcLean.Impl.ISA.X86.KeyHash
