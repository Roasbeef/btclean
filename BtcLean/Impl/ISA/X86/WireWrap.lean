import BtcLean.Impl.ISA.X86.GoParts
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.WireRow

/-!
  # The wrappers of btcd's record writers on x86-64

  WriteTxOut and WriteOutPoint get a buffer, defer its return and pass their
  arguments to a function that writes the record. The compiler gives both the
  same instructions and the same frame. Only the distances to other code and
  data differ.
-/

namespace BtcLean.Impl.ISA.X86.Wire.Wrap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Port)

/-- The frame of a wrapper and its four argument slots. -/
abbrev layout : Layout := ⟨160, 32⟩

/-- The arguments that a wrapper saves. -/
abbrev saved (row tab sink link : Word) : Fields :=
  [(168, 8, tab), (176, 8, sink), (192, 8, row), (160, 8, link)]

/-- The words of the frame while the record is written. The closure of the
deferred function `defer` starts at the offset 80. -/
abbrev armed (defer sp chan b row tab sink link : Word) : Fields :=
  [(144, 8, sp + word 80), (96, 8, b), (112, 8, 8), (104, 8, 8), (88, 8, chan),
    (80, 8, defer)] ++ saved row tab sink link

/-- The arguments of a wrapper. The writers ignore the protocol version and the
version of the transaction. -/
def Args (row tab sink : Word) (s : State) : Prop :=
  s.regs 0 = tab ∧ s.regs 3 = sink ∧ s.regs 6 = row

/-- The runs of the blocks of a wrapper. The function at `callee` writes the
record, and the function at `defer` returns the buffer. -/
structure Blocks (here : Word) (code : Array (BitVec 8)) (defer callee : Word) : Prop where
  /-- All return addresses are canonical. -/
  low : here.toNat < 2 ^ 40
  /-- It saves its arguments. -/
  enter :
    ∀ {p : Permissions} {H : GoHeap} {sp g row tab sink link : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem [(160, 8, link)] 0 s.mem →
    Linked p I start (here, code) → Canonical p → Runs here (sp + word 160) g s →
    Args row tab sink s →
    CheckedArrives p s fun u =>
      Runs (here + 74) sp g u ∧
      Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 u.mem
  /-- It asks the pool for a buffer. The header of the slice goes to the offset 120. -/
  ask :
    ∀ {p : Permissions} {H : GoHeap} {sp g row tab sink link : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 s.mem →
    Linked p I start (here, code) → Canonical p → 8 ≤ depth → Runs (here + 74) sp g s →
    Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8 →
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 m ∧
      Enters btcdAMD64SelectRecvBase (here + 120) sp g m u ∧ u.regs 0 = sp + word 120 ∧
      u.regs 3 = readLE start btcdAMD64BinarySerializer 8
  /-- The pool had no buffer, so it allocates one. -/
  miss :
    ∀ {p : Permissions} {H : GoHeap} {sp g row tab sink link : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 s.mem →
    Linked p I start (here, code) → Canonical p → 8 ≤ depth → Runs (here + 120) sp g s →
    (s.regs 0).truncate 8 = 0#8 →
    CheckedArrives p s fun u =>
      Enters btcdAMD64MakeSliceBase (here + 159) sp g s.mem u ∧ u.regs 0 = btcdAMD64ByteTypeBase ∧
      u.regs 3 = 8 ∧ u.regs 1 = 8
  /-- It uses the new slice. -/
  made :
    ∀ {p : Permissions} {H : GoHeap} {sp g row tab sink link : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 s.mem →
    Linked p I start (here, code) → Runs (here + 159) sp g s →
    CheckedArrives p s fun u =>
      Runs (here + 168) sp g u ∧ u.regs 2 = s.regs 0 ∧ u.regs 11 = 8 ∧ u.mem = s.mem
  /-- It uses the slice from the pool. -/
  hit :
    ∀ {p : Permissions} {H : GoHeap} {sp g row tab sink link : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 s.mem →
    Linked p I start (here, code) → Canonical p → Runs (here + 120) sp g s →
    (s.regs 0).truncate 8 ≠ 0#8 → readLE s.mem (sp + word 136) 8 = 8 →
    CheckedArrives p s fun u =>
      Runs (here + 168) sp g u ∧ u.regs 2 = readLE s.mem (sp + word 120) 8 ∧ u.regs 11 = 8 ∧
      u.mem = s.mem
  /-- It stores the slice in its frame. -/
  store :
    ∀ {p : Permissions} {H : GoHeap} {sp g b row tab sink link : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 s.mem →
    Linked p I start (here, code) → Canonical p → Runs (here + 168) sp g s → s.regs 2 = b →
    s.regs 11 = 8 →
    CheckedArrives p s fun u =>
      Runs (here + 203) sp g u ∧ u.regs 2 = b ∧ u.regs 11 = 8 ∧
      Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 u.mem
  /-- It defers the return of the buffer. -/
  arm :
    ∀ {p : Permissions} {H : GoHeap} {sp g b row tab sink link : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem (saved row tab sink link) 0 s.mem →
    Linked p I start (here, code) → Canonical p → Runs (here + 203) sp g s → s.regs 2 = b →
    s.regs 11 = 8 → Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8 →
    CheckedArrives p s fun u =>
      Runs (here + 264) sp g u ∧ u.regs 2 = b ∧ u.regs 11 = 8 ∧
      Kept p H layout sp g depth I start s.mem
        (armed defer sp (readLE start btcdAMD64BinarySerializer 8) b row tab sink link) 0 u.mem
  /-- It passes its own arguments and the buffer to the function that writes the record. -/
  body :
    ∀ {p : Permissions} {H : GoHeap} {sp g b row link chan : Word} {w : Port} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem (armed defer sp chan b row w.tab w.sink link) 0 s.mem →
    Linked p I start (here, code) → Canonical p → 8 ≤ depth → Runs (here + 264) sp g s →
    s.regs 2 = b → s.regs 11 = 8 →
    CheckedArrives p s fun u =>
      Enters callee (here + 319) sp g s.mem u ∧ Row w b row u
  /-- It keeps the results of that function and runs the deferred one. -/
  settle :
    ∀ {p : Permissions} {H : GoHeap} {sp g b row tab sink link chan : Word} {depth : Nat}
      {I : Word → Prop} {start : Memory} {s : State},
    Canonical p →
    Kept p H layout sp g depth I start s.mem (armed defer sp chan b row tab sink link) 0 s.mem →
    Linked p I start (here, code) → 8 ≤ depth → Runs (here + 319) sp g s → s.regs 0 = 0 →
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        ((64, 8, 0) :: armed defer sp chan b row tab sink link) 0 m ∧
      Enters defer (here + 348) sp g m u ∧ u.regs 2 = sp + word 80
  /-- It returns the error of the function that writes the record. -/
  leave :
    ∀ {p : Permissions} {H : GoHeap} {sp g link : Word} {depth : Nat} {I : Word → Prop}
      {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem [(64, 8, 0), (160, 8, link)] 0 s.mem →
    Linked p I start (here, code) → Canonical p → link.toNat < 2 ^ 47 → Runs (here + 348) sp g s →
    CheckedArrives p s fun u =>
      Runs link (sp + word 168) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem

/-- The return addresses of a wrapper are canonical. -/
theorem Blocks.ret {here defer callee x : Word} {code : Array (BitVec 8)}
    (h : Blocks here code defer callee) (small : x.toNat < 2 ^ 40) :
    (here + x).toNat < 2 ^ 47 := by
  have low := h.low
  rw [BitVec.toNat_add]
  omega

end BtcLean.Impl.ISA.X86.Wire.Wrap
