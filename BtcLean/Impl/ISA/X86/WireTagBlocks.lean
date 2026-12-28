import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.WireFast

/-!
  # The blocks of binary.Write on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Wire.Tag

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Port)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64BinaryWriteBase

/-- The frame of the routine and its six argument slots. -/
abbrev layout : Layout := ⟨208, 48⟩

/-- The arguments that the routine saves. -/
abbrev saved (type tab sink ptr link : Word) : Fields :=
  [(240, 8, btcdAMD64ZeroBase), (248, 8, type), (256, 8, ptr),
    (224, 8, sink), (216, 8, tab), (232, 8, btcdAMD64LittleEndianITabBase), (208, 8, link)]

/-- The arguments of the routine: the io.Writer, the byte order and
the value at `ptr`. -/
structure Args (type tab sink ptr : Word) (s : State) : Prop where
  /-- The method table of the writer. -/
  tab : s.regs 0 = tab
  /-- The object behind the writer. -/
  sink : s.regs 3 = sink
  /-- The method table of the byte order. -/
  order : s.regs 1 = btcdAMD64LittleEndianITabBase
  /-- The byte order. -/
  receiver : s.regs 7 = btcdAMD64ZeroBase
  /-- The type of the value. -/
  type : s.regs 6 = type
  /-- The address of the value. -/
  value : s.regs 8 = ptr

variable {p : Permissions} {H : GoHeap} {sp g b type tab sink ptr link z : Word} {depth : Nat}
  {I : Word → Prop} {start : Memory} {s : State}

/-- The routine saves its arguments and asks for the size of the value. -/
theorem measure (h : Kept p H layout sp g depth I start s.mem [(208, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryWrite)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 208) g s) (args : Args type tab sink ptr s) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (saved type tab sink ptr link) 0 m ∧
      Enters btcdAMD64BinaryDataSizeBase (here + 85) sp g m u ∧
      u.regs 0 = type := by
  obtain ⟨r0, r3, r1, r7, r6, r8⟩ := args
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 208 200 80 [(208, 8, link)]
  simp only [r1]
  go_put user code k text 232 8 btcdAMD64LittleEndianITabBase rfl
  go_step text run [r0]
  go_put user code k text 216 8 tab rfl
  go_step text run [r3]
  go_put user code k text 224 8 sink rfl
  go_step text run [r8]
  go_put user code k text 256 8 ptr rfl
  go_step text run [r6]
  go_put user code k text 248 8 type rfl
  go_step text run [r7]
  go_put user code k text 240 8 btcdAMD64ZeroBase rfl
  go_step text run [r6]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The routine asks for a slice with the size of the value. -/
theorem alloc (h : Kept p H layout sp g depth I start s.mem (saved type tab sink ptr link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryWrite)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 85) sp g s) (size : s.regs 0 = z)
    (some' : z = 4 ∨ z = 8) (ok : s.regs 3 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem ((80, 8, z) :: saved type tab sink ptr link) 0 m ∧
      Enters btcdAMD64MakeSliceBase (here + 124) sp g m u ∧
      u.regs 0 = btcdAMD64ByteTypeBase ∧ u.regs 3 = z ∧ u.regs 1 = z := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [size, ok]
  rw [ite_eq_right (by rcases some' with rfl | rfl <;> decide)]
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [size]
  go_put user code k text 80 8 z rfl
  go_step text run [size]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 4280320#64 = btcdAMD64ByteTypeBase by decide, rfl, rfl⟩

/-- The routine calls the encoder with the new slice. -/
theorem fast
    (h : Kept p H layout sp g depth I start s.mem ((80, 8, z) :: saved type tab sink ptr link)
      0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryWrite)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 124) sp g s) (slice : s.regs 0 = b) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        ((192, 8, b) :: (80, 8, z) :: saved type tab sink ptr link) 0 m ∧
      Enters btcdAMD64BinaryFastBase (here + 177) sp g m u ∧ Fast.Args type b ptr z u := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [slice]
  go_put user code k text 192 8 b rfl
  go_step text run [known% k 80 8 z, known% k 232 8 btcdAMD64LittleEndianITabBase,
    known% k 240 8 btcdAMD64ZeroBase, known% k 248 8 type, known% k 256 8 ptr]
  exact ⟨k.get user 80 8 (by decide), k.get user 232 8 (by decide), k.get user 240 8 (by decide),
    k.get user 248 8 (by decide), k.get user 256 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨slice, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The routine passes the slice to the Write method. -/
theorem send {lib : Library} {d : Nat} {w : Port} {first : Memory} {msg : List UInt8} {cost : Nat}
    (h : Bench p H layout w sp g depth I start first
      ((192, 8, b) :: (80, 8, z) :: saved type w.tab w.sink ptr link) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryWrite)) (user : Canonical p)
    (serves : w.Serves p lib H d I start) (deep : 8 ≤ depth) (run : Runs (here + 177) sp g s) :
    CheckedArrives p s fun u => Enters w.kind.entry (here + 215) sp g s.mem u ∧
      u.regs 0 = w.sink ∧ u.regs 3 = b ∧ u.regs 1 = z ∧ u.regs 7 = z := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% k 80 8 z, known% k 192 8 b, known% k 216 8 (w.tab),
    known% k 224 8 (w.sink), (h.method user serves).2]
  exact ⟨k.get user 80 8 (by decide), k.get user 192 8 (by decide), k.get user 216 8 (by decide),
    (h.method user serves).1, k.get user 224 8 (by decide), k.below user deep, w.kind.entry_low, _,
    .refl, ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The routine returns the error of the Write method. -/
theorem leave (h : Kept p H layout sp g depth I start s.mem [(208, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BinaryWrite)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 215) sp g s) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 216) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 208#64) 8 = link := k.holds (208, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link', r3]
  exact ⟨k.get user 200 8 (by decide), k.get user 208 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end BtcLean.Impl.ISA.X86.Wire.Tag
