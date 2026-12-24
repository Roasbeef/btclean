import BtcLean.Impl.ISA.RV64.ProgramScript
import BtcLean.Impl.ISA.RV64.TreeSteps
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # payToPubKeyHashScript of btcd on RV64

  This module joins the blocks of the function with its five runtime calls.

  Checked claims:
  * For a program of 20 bytes the function returns a new slice with the key
    hash script of the program and a nil error.
  * It changes only its spill slot, the unused stack and free heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The code and the constants of the function and of its calls. -/
structure PayTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (e : Nat) : Prop where
  /-- The function. -/
  code : Linked p I m (pay, btcdRV64PayToPubKeyHashScript)
  /-- The jump to newobject. -/
  objectJump : Linked p I m (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)
  /-- newobject. -/
  object : Linked p I m (btcdRV64NewObjectBase, btcdRV64NewObject)
  /-- The jump to growslice. -/
  growJump : Linked p I m (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline)
  /-- growslice. -/
  grow : Linked p I m (btcdRV64GrowSliceBase, btcdRV64GrowSlice)
  /-- The jump to memmove. -/
  moveJump : Linked p I m (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline)
  /-- memmove. -/
  move : Linked p I m (btcdRV64MemmoveBase, btcdRV64Memmove)
  /-- The jump to growsliceBuf. -/
  bufferJump : Linked p I m (btcdRV64GrowSliceBufTrampolineBase, btcdRV64GrowSliceBufTrampoline)
  /-- growsliceBuf. -/
  buffer : Linked p I m (btcdRV64GrowSliceBufBase, btcdRV64GrowSliceBuf)
  /-- The jump to moveSliceNoScan. -/
  copyJump : Linked p I m
    (btcdRV64MoveSliceNoScanTrampolineBase, btcdRV64MoveSliceNoScanTrampoline)
  /-- moveSliceNoScan. -/
  copy : Linked p I m (btcdRV64MoveSliceNoScanBase, btcdRV64MoveSliceNoScan)
  /-- The type of the first object. -/
  header : Constant p I m (btcdRV64Bytes3TypeBase, btcdRV64Bytes3Type)
  /-- The type of a byte. -/
  byte : Constant p I m (btcdRV64ByteTypeBase, btcdRV64ByteType)
  /-- The contract of newobject. -/
  makes : MakesHeader p lib H e
  /-- The contract of growslice. -/
  grows : GrowsHeader p lib H e
  /-- The contract of memmove. -/
  moves : Moves p lib
  /-- The contract of growsliceBuf. -/
  buffers : GrowsBuffer p lib H e
  /-- The contract of moveSliceNoScan. -/
  copies : MovesSlice p lib H e

/-- The room that the function takes from the heap. -/
def payCost (H : GoHeap) : Nat := H.charge 3 + H.charge 24 + H.charge 32

/-- The return of the function. -/
def Paid (p : Permissions) (H : GoHeap) (digest : List UInt8) (s t : State) : Prop :=
  Back s t ∧ t.regs 11 = 25 ∧ t.regs 12 = 32 ∧ t.regs 13 = 0 ∧ Gives p H 32 s t ∧
    Stored (t.regs 10) (Script.payToPubKeyHashScript digest) t.mem ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 8)] (payCost H) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {s : State}
  {D e : Nat} {digest : List UInt8}

/-- A slice with known contents holds each of its bytes. -/
theorem stored_of {b : Word} {bytes : List UInt8} {m : Memory} {n : Nat}
    (value : ShaReply.argument m b (word n) = bytes) : Stored b bytes m := by
  intro i hi
  subst value
  simp [ShaReply.argument]

/-- A block that changes only the frame keeps the contents of a new object. -/
private theorem keeps {a b sp g o : Word} {depth cost n : Nat} {l l' : Fields}
    {first : Memory} {t : State} {bytes : List UInt8} {start : Memory}
    (h : InPay p H sp g depth I start first a l cost s)
    (k : InPay p H sp g depth I start s.mem b l' 0 t)
    (own : GoLocals.Fresh p H ⟨sp, depth, 160⟩ I first s.mem [(o, n)])
    (held : Stored o bytes s.mem) (fits : bytes.length ≤ n) (small : n < 2 ^ 63) :
    GoLocals.Fresh p H ⟨sp, depth, 160⟩ I first t.mem [(o, n)] ∧ Stored o bytes t.mem := by
  obtain ⟨own, same⟩ := h.keeps k own (by decide)
  exact ⟨own, stored_of ((same _ fits (by omega)).trans
    (ShaReply.reads rfl (by omega) held))⟩

/-- The function returns the key hash script. -/
theorem payRun (tools : PayTools p lib H I s.mem e) (pc : s.pc = pay)
    (frame : GoFrame p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : e + 144 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (size : s.regs 11 = 20) (length : digest.length = 20)
    (program : Span I (s.regs 10) 20 ∧ Span p.readable (s.regs 10) 20)
    (bytes : Stored (s.regs 10) digest s.mem) (room : payCost H ≤ H.room s.mem) :
    Served p lib (Paid p H digest s) s := by
  unfold payCost at room
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 16⟩ (s.regs 27) I s.mem s.mem [(8, 8)] [] 0
      s.mem := ⟨frame, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (payEnter tools.code base (by omega) pc rfl rfl rfl rfl size)
    fun t ⟨ht, t1, t10⟩ => ?_
  -- The object of three bytes.
  refine ht.hop (hopHeader tools.objectJump) fun u hu regs _ => ?_
  have u1 := (regs 1 (by decide)).trans t1
  refine (tools.makes I s.mem u (hu.enter tools.object u1 (by decide) (by omega) (by decide))
    ((regs 10 (by decide)).trans t10) (tools.header.now hu.locals.frame) tools.header.1
    (by have := hu.locals.effect.grown.room; omega)).run
    fun t ⟨back, ⟨read, write, free, live⟩, effect⟩ => ?_
  have own : GoLocals.Fresh p H ⟨s.regs 2 - word 144, D - 144, 160⟩ I s.mem t.mem
      [(t.regs 10, 3)] := fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨.fresh hu.locals.frame read write free live,
      fun i hi was => free i hi (hu.locals.effect.grown.live _ was)⟩
  have ht := hu.reply u1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  clear regs u1 back read write free live effect hu
  -- The array of 24 bytes.
  refine .block (payHeader tools.code ht rfl own) fun u ⟨hu, own, held, u1, u10, u11, u12, u13,
    u14⟩ => ?_
  generalize t.regs 10 = o at *
  refine hu.hop (hopGrow tools.growJump) fun v hv regs vm => ?_
  have v1 := (regs 1 (by decide)).trans u1
  have v10 := (regs 10 (by decide)).trans u10
  have owned := (own _ (List.mem_singleton_self _)).1
  refine (tools.grows I s.mem v (hv.enter tools.grow v1 (by decide) (by omega) (by decide))
    ((regs 11 (by decide)).trans u11) ((regs 12 (by decide)).trans u12)
    ((regs 13 (by decide)).trans u13) ((regs 14 (by decide)).trans u14)
    (tools.byte.now hv.locals.frame) tools.byte.1 ?_
    (by have := hv.locals.effect.grown.room; omega)).run
    fun t ⟨back, t11, t12, ⟨read, write, free, live⟩, copied, effect⟩ => ?_
  · rw [v10, hv.stack, vm]
    exact Source.enter (a := ⟨s.regs 2 - word 144, D - 144, 160⟩) (.owned owned) hu.locals.frame
      (by dsimp only; omega) (by dsimp only; decide)
  have own : GoLocals.Fresh p H ⟨s.regs 2 - word 144, D - 144, 160⟩ I s.mem t.mem
      [(t.regs 10, 24)] := fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨.fresh hv.locals.frame read write free live,
      fun i hi was => free i hi (hv.locals.effect.grown.live _ was)⟩
  have held : Stored (t.regs 10) [0x76, 0xa9, 0x14] t.mem := fun i hi => by
    rw [copied i hi, v10, vm]
    exact held i hi
  have ht := hv.reply v1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  clear regs v1 v10 vm back read write free live copied effect hv hu owned t11 u1 u10 u11 u12 u13
    u14
  -- The program behind the opcodes.
  refine .block (payMove tools.code ht.restart rfl t12) fun u ⟨hu, u1, u10, u11, u12⟩ => ?_
  obtain ⟨own, held⟩ := keeps ht hu own held (by simp) (by decide)
  have hu := ht.resume hu
  generalize t.regs 10 = arr at *
  refine hu.moveWith (off := 3) (n := 20) tools.moves tools.moveJump tools.move u1 (by decide) own
    u10 u11 u12 (by decide) (by decide) program.2 fun t ht own' moved kept => ?_
  have held : Stored arr ([0x76, 0xa9, 0x14] ++ digest) t.mem := by
    have input := hu.locals.frame
    have copy : Stored (arr + word 3) digest t.mem := stored_of (moved.trans
      ((input.argument (len := word 20) program.1).trans
        (ShaReply.reads (by rw [length]) (by omega) bytes)))
    intro i hi
    by_cases low : i < 3
    · rw [kept i low, List.getElem_append_left (by simpa using low)]
      exact held i (by simpa using low)
    rw [List.length_append] at hi
    have at_ : arr + word i = arr + word 3 + word (i - 3) := by
      rw [BitVec.add_assoc]
      refine congrArg (arr + ·) (Eq.trans ?_ (BitVec.ofNat_add 3 (i - 3)))
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [at_, List.getElem_append_right (by simp; omega)]
    exact copy (i - 3) (by simp at hi ⊢; omega)
  clear own kept moved u1 u10 u11 u12 hu
  have owned := (own' _ (List.mem_singleton_self _)).1
  -- The buffer in the frame.
  refine .block (payBuffer tools.code ht) fun u ⟨hu, um, u1, u10, u11, u12, u13, u14, u15,
    u16⟩ => ?_
  refine hu.hop (hopBuffer tools.bufferJump) fun v hv regs vm => ?_
  have v1 := (regs 1 (by decide)).trans u1
  have v10 := (regs 10 (by decide)).trans u10
  have v2 := hv.stack
  refine (tools.buffers I s.mem v 104 (hv.enter tools.buffer v1 (by decide) (by omega) (by decide))
    ((regs 11 (by decide)).trans u11) ((regs 12 (by decide)).trans u12)
    ((regs 13 (by decide)).trans u13) ((regs 14 (by decide)).trans u14)
    (((regs 15 (by decide)).trans u15).trans (by rw [v2])) ((regs 16 (by decide)).trans u16)
    (by decide) (tools.byte.now hv.locals.frame) tools.byte.1 ?_).run
    fun t ⟨back, t10, t11, t12, copied, effect⟩ => ?_
  · rw [v10, v2, vm, um]
    exact Source.enter (a := ⟨s.regs 2 - word 144, D - 144, 160⟩) (.owned owned) ht.locals.frame
      (by dsimp only; omega) (by dsimp only; decide)
  have parts : [(v.regs 2 + 8, 56), (v.regs 2 + word 104, 32)] =
      [] ++ GoLocals.parts ⟨s.regs 2 - word 144, D - 144, 160⟩ [(8, 56), (104, 32)] := by
    rw [v2]
    rfl
  rw [v2, vm, um, v10] at copied
  rw [parts, v2] at effect
  have ht : InPay p H (s.regs 2 - word 144) (s.regs 27) (D - 144) I s.mem s.mem (pay + 160)
      [(0, 8, s.regs 1)] _ t :=
    ⟨back.1.trans v1, back.2.1.trans v2, back.2.2.trans hv.thread,
      hv.locals.step effect (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ [(8, 56), (104, 32)], r.1 + r.2 ≤ 160; decide)⟩
  have held : Stored (s.regs 2 - word 144 + word 104) ([0x76, 0xa9, 0x14] ++ digest) t.mem :=
    fun i hi => (copied i (by simp at hi; omega)).trans (held i hi)
  clear copied effect parts regs v1 v10 v2 hv vm um u1 u10 u11 u12 u13 u14 u15 u16 hu own' owned
  -- The copy on the heap.
  refine .block (payTail tools.code ht (t10.trans (by rw [← ht.stack, back.2.1])) t11 t12 held
    (by simp [length])) fun u ⟨hu, held, u1, u10, u11, u12, u13⟩ => ?_
  refine hu.hop (hopMoveSlice tools.copyJump) fun v hv regs vm => ?_
  have v1 := (regs 1 (by decide)).trans u1
  have v2 := hv.stack
  refine (tools.copies I s.mem v 104 (hv.enter tools.copy v1 (by decide) (by omega) (by decide))
    ((regs 10 (by decide)).trans u10) (((regs 11 (by decide)).trans u11).trans (by rw [v2]))
    ((regs 12 (by decide)).trans u12) ((regs 13 (by decide)).trans u13) (by decide)
    (by have := hv.locals.effect.grown.room; omega)).run
    fun t ⟨back, t11, t12, ⟨read, write, free, live⟩, copied, effect⟩ => ?_
  have earlier := hv.locals.effect.grown
  have ht := hv.reply v1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  refine .block (payLeave tools.code ht even) fun w ⟨pc, w2, w27, w10, w11, w12, w13, wm⟩ =>
    .done ⟨⟨pc, w2.trans (BitVec.sub_add_cancel _ _), w27⟩, w11.trans t11, w12.trans t12, w13,
      ?_, ?_, ?_⟩
  · unfold Gives
    rw [w10, wm]
    exact ⟨read, write, fun i hi was => free i hi (earlier.live _ was), live⟩
  · rw [w10, wm]
    have shape : Script.payToPubKeyHashScript digest =
        [0x76, 0xa9, 0x14] ++ digest ++ [0x88, 0xac] := by rw [Spend.keyHashEncoding length]; simp
    rw [shape]
    intro i hi
    have hi' : i < 25 := by simpa [length] using hi
    rw [copied i (by omega), v2, vm]
    exact held i hi
  rw [wm]
  have locals := ht.locals.forget (List.forall_mem_nil _)
  exact ((locals.weaken (more := payCost H) (by unfold payCost; omega)).higher (k := 144)
    (a := ⟨s.regs 2, D, 16⟩) (area := [(8, 8)]) (l := []) frame (by dsimp only; omega)).effect

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
