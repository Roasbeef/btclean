import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.WireFastBlocks
import BtcLean.Impl.ISA.RV64.WireGate
import BtcLean.Impl.ISA.RV64.WireStand
import BtcLean.Impl.ISA.RV64.WireTags

/-!
  # The blocks of binary.Write on RV64

  binary.Write asks for the size of the value, takes a slice from the allocator,
  lets encodeFast store the bytes and passes the slice to the Write method of the
  writer.

  Checked claims:
  * Each block saves its values in the frame and passes the arguments of the
    next call. The last block returns the error of the Write method.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.Tag

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64BinaryWriteBase

/-- The frame of the routine and its six argument slots. -/
abbrev layout : Layout := ⟨208, 48⟩

/-- The saved arguments. -/
abbrev saved (type tab sink ptr link : Word) : Fields :=
  [(240, 8, btcdRV64ZeroBase), (248, 8, type), (256, 8, ptr), (224, 8, sink), (216, 8, tab),
    (232, 8, btcdRV64LittleEndianITabBase), (0, 8, link)]

/-- The arguments of the routine: the io.Writer, the byte order and
the value at `ptr`. -/
structure Args (type tab sink ptr : Word) (s : State) : Prop where
  /-- The method table of the writer. -/
  tab : s.regs 10 = tab
  /-- The object behind the writer. -/
  sink : s.regs 11 = sink
  /-- The method table of the byte order. -/
  order : s.regs 12 = btcdRV64LittleEndianITabBase
  /-- The byte order. -/
  receiver : s.regs 13 = btcdRV64ZeroBase
  /-- The type of the value. -/
  type : s.regs 14 = type
  /-- The address of the value. -/
  value : s.regs 15 = ptr

variable {p : Permissions} {H : GoHeap} {S : Spot} {b type tab sink ptr link z : Word}
  {s : State}

/-- The routine saves its arguments and asks for the size of the value. -/
theorem measure (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryWrite))
    (run : Runs here (S.sp + word 208) S.g s) (back : s.regs 1 = link)
    (args : Args type tab sink ptr s) :
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem (saved type tab sink ptr link) m ∧
      Enters btcdRV64BinaryDataSizeBase (here + 72) S.sp S.g m u ∧ u.regs 10 = type := by
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := args
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  wire_open code k text run 208 128 back
  rv_step text run [r12]
  wire_put code k text 232 btcdRV64LittleEndianITabBase rfl
  rv_step text run [r10]
  wire_put code k text 216 tab rfl
  rv_step text run [r11]
  wire_put code k text 224 sink rfl
  rv_step text run [r15]
  wire_put code k text 256 ptr rfl
  rv_step text run [r14]
  wire_put code k text 248 type rfl
  rv_step text run [r13]
  wire_put code k text 240 btcdRV64ZeroBase rfl
  rv_step text run [r14]
  exact ⟨_, .refl, _, k, ⟨⟨rfl, rfl, run.thread⟩, rfl, rfl⟩, rfl⟩

/-- The routine asks for a slice with the size of the value. -/
theorem alloc (h : Held p H layout S s.mem (saved type tab sink ptr link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryWrite)) (run : Runs (here + 72) S.sp S.g s)
    (size : s.regs 10 = z) (some' : z = 4 ∨ z = 8) (ok : s.regs 11 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem ((88, 8, z) :: saved type tab sink ptr link) m ∧
      Enters btcdRV64MakeSliceBase (here + 98) S.sp S.g m u ∧
      u.regs 10 = btcdRV64ByteTypeBase ∧ u.regs 11 = z ∧ u.regs 12 = z := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [size, ok]
  rw [ite_eq_right (by rcases some' with rfl | rfl <;> decide)]
  rv_step text run [ok]
  rw [ite_eq_right (by decide)]
  rv_step text run [size]
  wire_put code k text 88 z rfl
  rv_step text run [size]
  exact ⟨_, .refl, _, k, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + 3372576#64 = _ by decide, rfl, rfl⟩

/-- The routine calls the encoder with the new slice. -/
theorem fast (h : Held p H layout S s.mem ((88, 8, z) :: saved type tab sink ptr link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryWrite)) (run : Runs (here + 98) S.sp S.g s)
    (slice : s.regs 10 = b) :
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem ((200, 8, b) :: (88, 8, z) :: saved type tab sink ptr link) m ∧
      Enters btcdRV64BinaryFastBase (here + 116) S.sp S.g m u ∧ Fast.Args type b ptr z u := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [slice]
  wire_put code k text 200 b rfl
  have kept := k.kept
  rv_step text run [rv_known% kept 88 8 z, rv_known% kept 232 8 btcdRV64LittleEndianITabBase,
    rv_known% kept 240 8 btcdRV64ZeroBase, rv_known% kept 248 8 type, rv_known% kept 256 8 ptr]
  exact ⟨kept.load 88 (by decide) (by decide), kept.load 232 (by decide) (by decide),
    kept.load 240 (by decide) (by decide), kept.load 248 (by decide) (by decide),
    kept.load 256 (by decide) (by decide), _, .refl, _, k,
    ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, ⟨slice, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

variable {lib : Library} {d cost : Nat} {first : Memory} {msg : List UInt8}

/-- The routine passes the slice to the Write method. -/
theorem send (h : Line p H S 264 msg s.mem)
    (k : Held p H layout S s.mem ((200, 8, b) :: (88, 8, z) :: saved type S.tab S.d ptr link) s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryWrite)) (serves : S.Serves p lib H d)
    (run : Runs (here + 116) S.sp S.g s) :
    CheckedArrives p s fun u => Enters S.entry (here + 134) S.sp S.g s.mem u ∧
      u.regs 10 = S.d ∧ u.regs 11 = b ∧ u.regs 12 = z ∧ u.regs 13 = z := by
  have ex := code.1
  have text := k.now code
  dsimp only at text ex
  have method := h.method serves
  have kept := k.kept
  refine from_pc run.pc ?_
  rv_step text run [rv_known% kept 88 8 z, rv_known% kept 200 8 b, rv_known% kept 216 8 (S.tab),
    rv_known% kept 224 8 (S.d), method.2]
  exact ⟨kept.load 88 (by decide) (by decide), kept.load 200 (by decide) (by decide),
    kept.load 216 (by decide) (by decide), method.1, kept.load 224 (by decide) (by decide), _,
    .refl,
    ⟨⟨S.site, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The routine returns the error of the Write method. -/
theorem leave (h : Held p H layout S s.mem [(0, 8, link)] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryWrite)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 134) S.sp S.g s) (r11 : s.regs 11 = 0) :
    CheckedArrives p s fun u => Runs link (S.sp + word 208) S.g u ∧ u.regs 10 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  have ⟨back, read⟩ := h.kept.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [back, even, r11]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.Wire.Tag
