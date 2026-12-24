import BtcLean.Impl.ISA.TaprootSeat
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # A Go routine and its callee on x86-64

  A CALL moves the stack pointer below the frame of the caller and stores the
  return address there. The caller sees no other change. A proof can therefore
  keep the frame of the caller while the callee runs.

  Checked claims:
  * The callee gets the frame, the buffer and the slices of the caller.
  * The return address is not visible to the caller.
  * After the return the caller has its own stack pointer.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The callee at `base` starts, and it returns to `ret` with the stack pointer
`sp`. -/
structure Calls (base ret sp g : Word) (s : State) : Prop where
  /-- The registers at the entry. -/
  run : Runs base (sp - 8) g s
  /-- The return address on the stack. -/
  link : readLE s.mem (sp - 8) 8 = ret
  /-- It is canonical. -/
  canonical : ret.toNat < 2 ^ 47

variable {p : Permissions} {H : GoHeap} {base ret sp g src o ptr cap : Word} {s t : State}
  {depth top d slots n k cost : Nat} {I : Word → Prop} {start first m heap : Memory}
  {code : Array (BitVec 8)} {msg : List UInt8} {rs qs : List (Word × Nat)}

namespace Calls

/-- A state after a CALL. -/
theorem of (h : Enters base ret sp g m s) (canonical : ret.toNat < 2 ^ 47) :
    Calls base ret sp g s := by
  refine ⟨h.1, ?_, canonical⟩
  rw [h.2]
  exact Scan.read_eight _ _ _

/-- The words above the return address belong to the caller. -/
theorem up (h : Calls base ret sp g s) : s.regs 4 + 8 = sp := by
  rw [h.run.stack, BitVec.sub_add_cancel]

/-- The CALL gives the entry of the library function. -/
theorem enter (h : Calls base ret sp g s) (f : GoFrame p H ⟨sp, depth, top⟩ g I start s.mem)
    (text : Linked p I start (base, code)) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top) :
    GoEnter p H d slots base code I start s := by
  have frame := f.callee (k := 8) (d := d) (top := slots) deep fits rfl
  refine ⟨⟨h.run.pc, rfl, rfl, h.run.low, h.run.high⟩, text.now f, ?_, ?_⟩
  · rw [h.run.stack, h.link]
    exact h.canonical
  rw [h.run.stack, h.run.thread]
  exact frame

/-- The caller continues at the return address. -/
theorem back (h : Calls base ret sp g s) (back : Back s t) : Runs ret sp g t := by
  unfold Back at back
  rwa [h.run.stack, h.link, h.run.thread, BitVec.sub_add_cancel] at back

/-- A slice of the caller, as the callee sees it. -/
theorem source (h : Calls base ret sp g s) (f : GoFrame p H ⟨sp, depth, top⟩ g I start s.mem)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top)
    (k : Source p H ⟨sp, depth, top⟩ s.mem src n) :
    Source p H ⟨s.regs 4, d, slots⟩ s.mem src n := by
  rw [h.run.stack]
  exact k.callee f.held (k := 8) deep fits

/-- A part of the caller's frame is a slice for the callee if it lies above
the words that the callee may use. -/
theorem slot {off : Nat} (h : Calls base ret sp g s)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start s.mem) (deep : 8 + d ≤ depth) (over : k ≤ off)
    (inner : off + n ≤ top) : Source p H ⟨s.regs 4, d, 8 + k⟩ s.mem (sp + word off) n := by
  have wide : 8 + (off + n) ≤ 8 + top := by omega
  have frame := f.callee (k := 8) (d := d) (top := 8 + (off + n)) deep wide rfl
  have source := Source.slot frame (d := d) (top := 8 + k) (off := 8 + off) (n := n)
    (Nat.le_refl d) (by omega) (by change 8 + off + n ≤ 8 + (off + n); omega)
  have at_ : sp - word 8 + word (8 + off) = sp + word off := by
    rw [show word (8 + off) = word 8 + word off from BitVec.ofNat_add 8 off, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  rw [h.run.stack]
  change Source p H ⟨sp - word 8, d, _⟩ s.mem (sp - word 8 + word (8 + off)) n at source
  rwa [at_] at source

/-- The buffer of the caller, as the callee sees it. -/
theorem buffer (h : Calls base ret sp g s) (f : GoFrame p H ⟨sp, depth, top⟩ g I start s.mem)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top)
    (k : GoBuffer p H ⟨sp, depth, top⟩ I first o ptr cap msg s.mem) :
    GoBuffer p H ⟨s.regs 4, d, slots⟩ I first o ptr cap msg s.mem := by
  rw [h.run.stack]
  exact { k with
    head := k.head.callee f (k := 8) deep fits
    data := k.data.callee f (k := 8) deep fits }

/-- The effect of the callee, as the caller sees it. -/
theorem effect (h : Calls base ret sp g s) (f : GoFrame p H ⟨sp, depth, top⟩ g I start s.mem)
    (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (s.regs 4) (qs ++ [(s.regs 4 + 8, n)]) cost s.mem heap) :
    GoEffect p writerAssert H sp (qs ++ GoLocals.parts ⟨sp, depth, top⟩ [(0, n)]) cost s.mem
      heap := by
  rw [h.up, h.run.stack] at e
  have same : GoLocals.parts ⟨sp, depth, top⟩ [(0, n)] = [(sp, n)] :=
    congrArg (fun a => [(a, n)]) (BitVec.add_zero sp)
  rw [same]
  exact f.lift (k := 8) deep e fun r mem => .inr ⟨r, mem, .refl _⟩

end Calls

end BtcLean.Impl.ISA.X86
