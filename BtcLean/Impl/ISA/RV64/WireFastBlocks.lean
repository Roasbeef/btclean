import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.WireIntegers
import BtcLean.Impl.ISA.RV64.WireStand

/-!
  # The blocks of the fast encoder of encoding/binary on RV64

  encodeFast compares the hash in the type descriptor with constants. A search
  over these comparisons leads to the case of the type. For an int32 two bounds
  come from read-only memory.

  Checked claims:
  * The first block saves the arguments.
  * The comparisons lead to the case of a uint32, an int32 or an int64.
  * The case calls the method of the byte order with the slice and the value.
  * The last block returns.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (readText)
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S : Spot} {n : Integer}
  {b ptr link : Word} {s : State}

namespace Fast

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64BinaryFastBase

/-- The frame of the routine and its seven argument slots. -/
abbrev layout : Layout := ⟨184, 56⟩

/-- The arguments of the routine: the slice of `size` bytes at `b`, the byte order
and the value at `ptr`. -/
structure Args (type b ptr size : Word) (s : State) : Prop where
  /-- The slice. -/
  slice : s.regs 10 = b
  /-- Its length. -/
  len : s.regs 11 = size
  /-- Its capacity. -/
  cap : s.regs 12 = size
  /-- The method table of the byte order. -/
  order : s.regs 13 = btcdRV64LittleEndianITabBase
  /-- The byte order. -/
  receiver : s.regs 14 = btcdRV64ZeroBase
  /-- The type of the value. -/
  type : s.regs 15 = type
  /-- The address of the value. -/
  value : s.regs 16 = ptr

/-- The routine saves its arguments and looks at the type. -/
theorem enter (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryFast))
    (run : Runs here (S.sp + word 184) S.g s) (back : s.regs 1 = link)
    (args : Args (Integer.type n).1 b ptr (word n.width) s) :
    CheckedArrives p s fun u => Runs (here + 82) S.sp S.g u ∧
      Args (Integer.type n).1 b ptr (word n.width) u ∧
      Held p H layout S s.mem [(0, 8, link)] u.mem := by
  obtain ⟨r10, r11, r12, r13, r14, r15, r16⟩ := args
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  wire_open code k text run 184 128 back
  rv_step text run []
  wire_lose code k text 192 8
  rv_step text run []
  wire_lose code k text 216 8
  rv_step text run []
  wire_lose code k text 224 8
  rv_step text run []
  wire_lose code k text 232 8
  rv_step text run []
  wire_lose code k text 240 8
  rv_step text run [r15]
  rw [ite_eq_right (by cases n <;> decide)]
  rv_step text run []
  wire_lose code k text 208 8
  rv_step text run []
  wire_lose code k text 200 8
  rv_step text run []
  wire_lose code k text 192 8
  rv_step text run []
  wire_lose code k text 224 8
  rv_step text run []
  wire_lose code k text 216 8
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, ⟨r10, r11, r12, r13, r14, r15, r16⟩, k⟩

/-- The state between two comparisons at the offset `off`. The register T0 holds
the hash of the type. -/
def Look (S : Spot) (type hash b ptr size off : Word) (m : Memory) (u : State) : Prop :=
  Runs (here + off) S.sp S.g u ∧ u.regs 5 = hash ∧ Args type b ptr size u ∧ u.mem = m

/-- The routine loads the hash of the type. -/
theorem load {type hash size : Word} (text : Text.Mapped here btcdRV64BinaryFast s.mem)
    (ex : TextAccess p here btcdRV64BinaryFast.size)
    (value : readLE s.mem (type + 16) 4 = hash) (read : DataAccess p.readable (type + 16) 4)
    (run : Runs (here + 82) S.sp S.g s) (args : Args type b ptr size s) :
    CheckedArrives p s (Look S type hash b ptr size 86 s.mem) := by
  have r15 := args.type
  refine from_pc run.pc ?_
  rv_step text 86 run [r15, value]
  exact ⟨read, _, .refl, ⟨rfl, run.stack, run.thread⟩, rfl, ⟨args.slice, args.len, args.cap,
    args.order, args.receiver, r15, args.value⟩, rfl⟩

/-- One comparison, then the rest. -/
theorem Look.next {type hash size off next : Word} {m : Memory} {post : State → Prop}
    (_ : Look S type hash b ptr size off m s)
    (step : CheckedArrives p s (Look S type hash b ptr size next m))
    (rest : ∀ t, Look S type hash b ptr size next m t → CheckedArrives p t post) :
    CheckedArrives p s post :=
  Method.arrives_bind step rest

/-- `hop text look at` follows the comparison after `look` and goes on at the
offset `at`. With `via` it passes the earlier offsets on the way. -/
local macro "hop " text:ident look:ident via:num* " to " stop:num : tactic => do
  let steps ← via.mapM fun mid => `(tactic| (
    rv_step $text:ident $mid:num run [r5, r15]
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)] | skip))
  let steps := #[← `(tactic| skip)] ++ steps
  `(tactic| (
    refine Look.next (next := $stop) $look ?_ fun _ $look => ?_
    · obtain ⟨run, r5, ⟨r10, r11, r12, r13, r14, r15, r16⟩, same⟩ := $look
      rw [← same] at $text:ident
      refine from_pc run.pc ?_
      ($[$steps]*)
      rv_step $text:ident $stop:num run [r5, r15]
      first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)] | skip
      exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, ⟨r10, r11, r12, r13, r14, r15, r16⟩,
        same⟩))

/-- `pick text look at` follows the comparison of the type itself, which ends at
the store. -/
local macro "pick " text:ident look:ident stop:num : tactic =>
  `(tactic| (
    obtain ⟨run, r5, ⟨r10, r11, r12, r13, r14, r15, r16⟩, same⟩ := $look
    rw [← same] at $text:ident
    refine from_pc run.pc ?_
    rv_step $text:ident $stop:num run [r5, r15]
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)] | skip
    exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨r10, r11, r12, r13, r14, r15, r16⟩, same⟩))

/-- The comparisons lead to the case of a uint32. -/
theorem unsigned (h : Held p H layout S s.mem [(0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryFast))
    (loaded : Integer.Loaded .uint32 p S.I S.start) (run : Runs (here + 82) S.sp S.g s)
    (args : Args btcdRV64Uint32TypeBase b ptr 4 s) :
    CheckedArrives p s fun u => Runs (here + 1266) S.sp S.g u ∧
      Args btcdRV64Uint32TypeBase b ptr 4 u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine Method.arrives_bind (load text ex (Integer.hash_eq .uint32
    (loaded.type.now h.kept.frame)) ⟨by decide, loaded.type.1.field 16 4 (by decide)⟩ run args)
    fun _ look => ?_
  hop text look to 924
  hop text look to 936
  hop text look to 1136
  hop text look to 1242
  hop text look to 1254
  pick text look 1266

/-- The comparisons lead to the case of an int64. -/
theorem amount (h : Held p H layout S s.mem [(0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryFast))
    (loaded : Integer.Loaded .int64 p S.I S.start) (run : Runs (here + 82) S.sp S.g s)
    (args : Args btcdRV64Int64TypeBase b ptr 8 s) :
    CheckedArrives p s fun u => Runs (here + 1414) S.sp S.g u ∧
      Args btcdRV64Int64TypeBase b ptr 8 u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine Method.arrives_bind (load text ex (Integer.hash_eq .int64
    (loaded.type.now h.kept.frame)) ⟨by decide, loaded.type.1.field 16 4 (by decide)⟩ run args)
    fun _ look => ?_
  hop text look to 924
  hop text look to 1334
  hop text look to 1346
  hop text look 1358 1398 to 1402
  pick text look 1414

/-- The comparisons lead to the case of an int32. Two of them take their bounds
from memory. -/
theorem signed (h : Held p H layout S s.mem [(0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryFast))
    (loaded : Integer.Loaded .int32 p S.I S.start) (run : Runs (here + 82) S.sp S.g s)
    (args : Args btcdRV64Int32TypeBase b ptr 4 s) :
    CheckedArrives p s fun u => Runs (here + 274) S.sp S.g u ∧
      Args btcdRV64Int32TypeBase b ptr 4 u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  have lowRun := loaded.bounds (btcdRV64BinaryLowHashBase, btcdRV64BinaryLowHash)
    (by simp [Integer.bounds])
  have highRun := loaded.bounds (btcdRV64BinaryHighHashBase, btcdRV64BinaryHighHash)
    (by simp [Integer.bounds])
  have low : readLE s.mem btcdRV64BinaryLowHashBase 8 = 0x92bb725d :=
    (readText (by decide +kernel) (lowRun.now h.kept.frame) 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  have high : readLE s.mem btcdRV64BinaryHighHashBase 8 = 0x92f0f757 :=
    (readText (by decide +kernel) (highRun.now h.kept.frame) 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  dsimp only at text ex
  refine Method.arrives_bind (load text ex (Integer.hash_eq .int32
    (loaded.type.now h.kept.frame)) ⟨by decide, loaded.type.1.field 16 4 (by decide)⟩ run args)
    fun _ look => ?_
  hop text look to 98
  hop text look to 112
  refine Look.next (next := 124) look ?_ fun _ look => ?_
  · obtain ⟨run, r5, ⟨r10, r11, r12, r13, r14, r15, r16⟩, same⟩ := look
    rw [← same] at text low
    refine from_pc run.pc ?_
    rv_step text 124 run [r5, r15]
    have at_ : here + (112#64 + (4689920 + -1056)) = btcdRV64BinaryLowHashBase := by decide
    rw [at_, low, ite_eq_right (by decide)]
    exact ⟨⟨by decide, lowRun.1.field 0 8 (by decide)⟩, _, .refl, ⟨rfl, run.stack, run.thread⟩, r5,
      ⟨r10, r11, r12, r13, r14, r15, r16⟩, same⟩
  refine Look.next (next := 262) look ?_ fun _ look => ?_
  · obtain ⟨run, r5, ⟨r10, r11, r12, r13, r14, r15, r16⟩, same⟩ := look
    rw [← same] at text high
    refine from_pc run.pc ?_
    rv_step text 218 run [r5, r15]
    rw [ite_eq_left (by decide)]
    rv_step text 226 run [r5, r15]
    have at_ : here + 4690744#64 = btcdRV64BinaryHighHashBase := by decide
    rw [at_, high]
    refine ⟨⟨by decide, highRun.1.field 0 8 (by decide)⟩, ?_⟩
    rv_step text 258 run [r5, r15]
    rw [ite_eq_left (by decide)]
    rv_step text 262 run [r5, r15]
    rw [ite_eq_right (by decide)]
    exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, ⟨r10, r11, r12, r13, r14, r15, r16⟩,
      same⟩
  pick text look 274

/-- The comparisons lead to the case of the type. -/
theorem select (h : Held p H layout S s.mem [(0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryFast))
    (loaded : Integer.Loaded n p S.I S.start) (run : Runs (here + 82) S.sp S.g s)
    (args : Args (Integer.type n).1 b ptr (word n.width) s) :
    CheckedArrives p s fun u => Runs (Integer.chosen n) S.sp S.g u ∧
      Args (Integer.type n).1 b ptr (word n.width) u ∧ u.mem = s.mem := by
  cases n
  · exact unsigned h code loaded run args
  · exact signed h code loaded run args
  exact amount h code loaded run args

private theorem narrow (x : Word) :
    ((x.setWidth 32).signExtend 64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega,
    decide_true, Bool.true_and, ite_true]

/-- The case loads the value and calls the method of the byte order. -/
theorem call (h : Held p H layout S s.mem [(0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryFast))
    (order : Constant p S.I S.start (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab))
    (run : Runs (Integer.chosen n) S.sp S.g s)
    (args : Args (Integer.type n).1 b ptr (word n.width) s)
    (read : Span p.readable ptr n.width) (lined : ptr.toNat % n.width = 0) :
    CheckedArrives p s fun u => Enters (Integer.put n).1 (Integer.after n) S.sp S.g s.mem u ∧
      u.regs 10 = btcdRV64ZeroBase ∧ u.regs 11 = b ∧ u.regs 12 = word n.width ∧
      (u.regs 14).setWidth (8 * n.width) =
        (readLE s.mem ptr n.width).setWidth (8 * n.width) := by
  obtain ⟨r10, r11, r12, r13, r14, r15, r16⟩ := args
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  have method := Integer.order_method n (order.now k.kept.frame)
  refine from_pc run.pc ?_
  cases n
  · change CheckedArrives p ⟨here + 1266, _, _⟩ _
    have method : readLE s.mem (btcdRV64LittleEndianITabBase + 32) 8 = btcdRV64PutUint32Base :=
      method
    rv_step text run [r10, r11, r12, r13, r14, r16, method]
    exact ⟨⟨lined, read⟩, ⟨by decide, order.1.field 32 8 (by decide)⟩, _, .refl,
      ⟨⟨show btcdRV64PutUint32Base &&& ~~~1 = _ by decide, run.stack, run.thread⟩, rfl, rfl⟩,
      rfl, rfl, rfl, by simp [put, Wire.Integer.width]⟩
  · change CheckedArrives p ⟨here + 274, _, _⟩ _
    have method : readLE s.mem (btcdRV64LittleEndianITabBase + 32) 8 = btcdRV64PutUint32Base :=
      method
    rv_step text run [r10, r11, r12, r13, r14, r16, method]
    exact ⟨⟨lined, read⟩, ⟨by decide, order.1.field 32 8 (by decide)⟩, _, .refl,
      ⟨⟨show btcdRV64PutUint32Base &&& ~~~1 = _ by decide, run.stack, run.thread⟩, rfl, rfl⟩,
      rfl, rfl, rfl, narrow _⟩
  · change CheckedArrives p ⟨here + 1414, _, _⟩ _
    have method : readLE s.mem (btcdRV64LittleEndianITabBase + 40) 8 = btcdRV64PutUint64Base :=
      method
    rv_step text run [r10, r11, r12, r13, r14, r16, method]
    exact ⟨⟨lined, read⟩, ⟨by decide, order.1.field 40 8 (by decide)⟩, _, .refl,
      ⟨⟨show btcdRV64PutUint64Base &&& ~~~1 = _ by decide, run.stack, run.thread⟩, rfl, rfl⟩,
      rfl, rfl, rfl, by simp [put, Wire.Integer.width]⟩

/-- The routine returns after the method. -/
theorem leave (h : Held p H layout S s.mem [(0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryFast)) (even : link &&& ~~~1 = link)
    (run : Runs (Integer.after n) S.sp S.g s) :
    CheckedArrives p s fun u => Runs link (S.sp + word 184) S.g u ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  have back := k.kept.holds (0, 8, link) (by field_mem)
  have read := k.kept.load 0 (by decide) (by decide)
  dsimp only at back
  rw [show S.sp + word 0 = S.sp from BitVec.add_zero _] at back read
  refine from_pc run.pc ?_
  cases n
  · change CheckedArrives p ⟨here + 1288, _, _⟩ _
    rv_step text run []
    rv_step text run [back]
    exact ⟨read, ⟨even, rfl, run.thread⟩, trivial⟩
  · change CheckedArrives p ⟨here + 296, _, _⟩ _
    rv_step text run []
    rv_step text run [back]
    exact ⟨read, ⟨even, rfl, run.thread⟩, trivial⟩
  · change CheckedArrives p ⟨here + 1436, _, _⟩ _
    rv_step text run []
    rv_step text run [back]
    exact ⟨read, ⟨even, rfl, run.thread⟩, trivial⟩

end Fast

end BtcLean.Impl.ISA.RV64.Wire
