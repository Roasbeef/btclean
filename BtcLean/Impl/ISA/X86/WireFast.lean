import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.X86.ExecuteWireTagSelect
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.WirePut
import BtcLean.Impl.ISA.X86.WireSize
import BtcLean.Impl.ISA.X86.WireTags

/-!
  # The fast encoder of encoding/binary on x86-64

  BinaryWrite uses this function for the four bytes of a uint32.

  Checked claims:
  * Every run with a uint32 value and the little-endian order writes the bytes
    of the value into the slice.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

/-- The method table of the little-endian order names PutUint32. -/
theorem order_method {m : Memory}
    (h : Mapped btcdAMD64LittleEndianITabBase btcdAMD64LittleEndianITab m) :
    readLE m (btcdAMD64LittleEndianITabBase + 32) 8 = btcdAMD64PutUint32Base :=
  (readText (by decide +kernel) h 32 8 (by decide +kernel)).trans (by decide +kernel)

namespace Fast

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64BinaryFastBase

/-- The frame of the routine and its seven argument slots. -/
abbrev layout : Layout := ⟨200, 56⟩

/-- The arguments of the routine: the slice of four bytes at `b`, the byte order
and the value at `ptr`. -/
structure Args (b ptr : Word) (s : State) : Prop where
  /-- The slice. -/
  slice : s.regs 0 = b
  /-- Its length. -/
  len : s.regs 3 = 4
  /-- Its capacity. -/
  cap : s.regs 1 = 4
  /-- The method table of the byte order. -/
  order : s.regs 7 = btcdAMD64LittleEndianITabBase
  /-- The byte order. -/
  receiver : s.regs 6 = btcdAMD64ZeroBase
  /-- The type of the value. -/
  type : s.regs 8 = btcdAMD64Uint32TypeBase
  /-- The address of the value. -/
  value : s.regs 9 = ptr

variable {p : Permissions} {H : GoHeap} {sp g b ptr link : Word} {depth : Nat}
  {I : Word → Prop} {start : Memory} {s : State}

/-- The routine saves its arguments and looks at the type. -/
theorem enter (h : Kept p H layout sp g depth I start s.mem [(200, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryFast)) (user : Canonical p)
    (run : Runs here (sp + word 200) g s) (args : Args b ptr s) :
    CheckedArrives p s fun u => Runs (here + 75) sp g u ∧ Args b ptr u ∧
      Kept p H layout sp g depth I start s.mem [(200, 8, link)] 0 u.mem := by
  obtain ⟨r0, r3, r1, r7, r6, r8, r9⟩ := args
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 200 192 72 [(200, 8, link)]
  go_spill user code k text 208 8
  go_step text run []
  go_spill user code k text 232 8
  go_step text run []
  go_spill user code k text 240 8
  go_step text run []
  go_spill user code k text 248 8
  go_step text run []
  go_spill user code k text 256 8
  go_step text run [r8]
  rw [ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    ⟨r0, r3, r1, r7, r6, r8, r9⟩, k⟩

/-- The routine saves the slice and the byte order once more. -/
theorem save (h : Kept p H layout sp g depth I start s.mem [(200, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryFast)) (user : Canonical p)
    (run : Runs (here + 75) sp g s) (args : Args b ptr s) :
    CheckedArrives p s fun u => Runs (here + 115) sp g u ∧ Args b ptr u ∧
      Kept p H layout sp g depth I start s.mem [(200, 8, link)] 0 u.mem := by
  obtain ⟨r0, r3, r1, r7, r6, r8, r9⟩ := args
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_spill user code k text 216 8
  go_step text run []
  go_spill user code k text 208 8
  go_step text run []
  go_spill user code k text 224 8
  go_step text run []
  go_spill user code k text 232 8
  go_step text run []
  go_spill user code k text 240 8
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨r0, r3, r1, r7, r6, r8, r9⟩, k⟩

/-- The case of uint32 calls the method of the byte order. -/
theorem call {v : UInt32}
    (h : Kept p H layout sp g depth I start s.mem [(200, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryFast)) (user : Canonical p) (deep : 8 ≤ depth)
    (order : Constant p I start (btcdAMD64LittleEndianITabBase, btcdAMD64LittleEndianITab))
    (run : Runs (here + 1145) sp g s) (args : Args b ptr s) (read : UserSpan p.readable ptr 4)
    (value : (readLE s.mem ptr 4).truncate 32 = v.toBitVec) :
    CheckedArrives p s fun u => Enters btcdAMD64PutUint32Base (here + 1187) sp g s.mem u ∧
      u.regs 0 = btcdAMD64ZeroBase ∧ u.regs 3 = b ∧ u.regs 1 = 4 ∧
      (u.regs 6).truncate 32 = v.toBitVec := by
  obtain ⟨r0, r3, r1, r7, r6, r8, r9⟩ := args
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r8]
  rw [ite_eq_right (by decide)]
  go_step text run [r0, r3, r1, r7, r6, r9, order_method (order.now k.frame)]
  exact ⟨read, user.read (order.1.field 32 8 (by decide)), k.below user deep,
    by dsimp only; decide, _, .refl, ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl,
    rfl, by simpa [put] using value⟩

/-- The routine returns after the method. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem [(200, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryFast)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 1187) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 208) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 200#64) 8 = link := k.holds (200, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run []
  go_step text run [link']
  exact ⟨k.get user 192 8 (by decide), k.get user 200 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

end Fast

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {b ptr : Word} {depth : Nat}
  {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run with a uint32 stores its bytes into the slice and returns. -/
theorem fast_run {v : UInt32}
    (enter : GoEnter p H depth 64 Fast.here btcdAMD64BinaryFast I start s) (needs : Tags p I start)
    (deep : 216 ≤ depth) (desk : Desk p H ⟨s.regs 4, depth, 64⟩ I w msg s.mem)
    (own : (b, 4) ∈ w.owns) (args : Fast.Args b ptr s)
    (source : Source p H ⟨s.regs 4, depth, 64⟩ s.mem ptr 4)
    (value : (readLE s.mem ptr 4).truncate 32 = v.toBitVec) :
    Served p lib (fun t => Back s t ∧ Stored b (Codec.encode v) t.mem ∧
      Wired p H w 56 0 msg s t) s := by
  have user := needs.user
  have code := needs.code (btcdAMD64BinaryFastBase, btcdAMD64BinaryFast) (by simp [tagTexts])
  have method := needs.code (btcdAMD64PutUint32Base, btcdAMD64PutUint32) (by simp [tagTexts])
  have desc := needs.data (btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type) (by simp [tagTables])
  have order := needs.data (btcdAMD64LittleEndianITabBase, btcdAMD64LittleEndianITab)
    (by simp [tagTables])
  have cell := needs.data (btcdAMD64BinaryFastUint32Base, btcdAMD64BinaryFastUint32)
    (by simp [tagTables])
  obtain ⟨sp, down, run, bench, close⟩ := Bench.place (L := Fast.layout) (d := 16) enter desk
    (show 200 + 16 ≤ depth by omega) (by decide)
  have source : Source p H ⟨sp, 16, Fast.layout.top⟩ s.mem ptr 4 := down ▸ source.callee (k := 200)
    (d := 16) (top := Fast.layout.top) enter.frame.held (show 200 + 16 ≤ depth by omega)
    (show 264 ≤ 200 + 64 by decide)
  have same {m heap : Memory} {l : Segwit.Fields} {cost : Nat}
      (k : Kept p H Fast.layout sp (s.regs 14) 16 I start m l cost heap)
      (source : Source p H ⟨sp, 16, Fast.layout.top⟩ m ptr 4) :
      readLE heap ptr 4 = readLE m ptr 4 := by
    simpa using k.load source 0 4 (by decide)
  refine Served.block (Fast.enter bench.kept code user run args) fun t ⟨run, args, k⟩ => ?_
  have value := (congrArg (BitVec.truncate 32) (same k source)).trans value
  have source := k.source source
  have bench := bench.turn k
  refine Served.block (Fast.save bench.kept code user run args) fun u ⟨run, args, k⟩ => ?_
  have value := (congrArg (BitVec.truncate 32) (same k source)).trans value
  have source := k.source source
  have bench := bench.turn k
  have slot : readLE u.mem btcdAMD64BinaryFastUint32Base 8 = Fast.here + 1145 :=
    (readText (by decide +kernel) (cell.now bench.kept.frame) 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  have pick := Execute.wireTagSelect (r := u.regs) (f := u.flags) (fs := u.fsBase)
    (code.now bench.kept.frame) code.1 (user.read (desc.1.field 16 4 (by decide)))
    (user.read cell.1) args.type (uint32_hash (desc.now bench.kept.frame)) slot
  refine Served.block (from_pc run.pc pick) fun x
    ⟨xpc, x4, _, x14, _, x46, x47, x0, x3, x1, x7, x6, x8, x9, xm⟩ => ?_
  rw [← xm] at bench value source
  refine Served.block (Fast.call bench.kept code user (by decide) order ⟨xpc, x4.trans run.stack,
    x14.trans run.thread, x46.trans run.low, x47.trans run.high⟩ ⟨x0.trans args.slice,
    x3.trans args.len, x1.trans args.cap, x7.trans args.order, x6.trans args.receiver,
    x8.trans args.type, x9.trans args.value⟩ (user.read source.1) value)
    fun y ⟨at_, y0, y3, y1, y6⟩ => ?_
  refine (put_run (at_.enter bench.kept.frame method (d := 8) (by decide) (by decide) (by decide))
    user method le_rfl (bench.lend at_ (by decide) (by decide)) own (by rw [y0]; decide) y3 y1
    y6).bind fun z ⟨back, stored, wired⟩ => ?_
  have bench := bench.pass at_ (by decide) wired (of_decide_eq_true rfl) (by decide)
  refine Served.block (Fast.leave bench.kept code user enter.canonical (at_.back back))
    fun q ⟨run, qm⟩ => .done ?_
  have ⟨back, wired⟩ := close (qm ▸ bench) run
  exact ⟨back, qm ▸ stored, wired⟩

end BtcLean.Impl.ISA.X86.Wire
