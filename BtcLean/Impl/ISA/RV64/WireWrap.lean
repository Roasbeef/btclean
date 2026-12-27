import BtcLean.Impl.ISA.RV64.WireHeld
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The wrappers of btcd's record writers on RV64

  WriteTxOut and WriteOutPoint get a buffer, defer its return and pass their
  arguments to a function that writes the record. The compiler gives both the
  same instructions and the same frame. Only the distances to other code and
  data differ.
-/

namespace BtcLean.Impl.ISA.RV64.Wire.Wrap

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs Enters Layout)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame of a wrapper and its four argument slots. -/
abbrev layout : Layout := ⟨160, 32⟩

/-- The arguments that a wrapper saves. -/
abbrev saved (row tab sink link : Word) : Fields :=
  [(168, 8, tab), (176, 8, sink), (192, 8, row), (0, 8, link)]

/-- The words of the frame while the record is written. The closure of the
deferred function `defer` starts at the offset 88. -/
abbrev armed (defer sp chan b row tab sink link : Word) : Fields :=
  [(152, 8, sp + word 88), (104, 8, b), (120, 8, 8), (112, 8, 8), (96, 8, chan),
    (88, 8, defer)] ++ saved row tab sink link

/-- The runs of the blocks of a wrapper. The function at `callee` writes the
record, and the function at `defer` returns the buffer. -/
structure Blocks (here : Word) (code : Array (BitVec 8)) (defer callee : Word) : Prop where
  /-- All return addresses are even. -/
  even : ∀ x : Word, x &&& ~~~1 = x → (here + x) &&& ~~~1 = here + x
  /-- It saves its arguments. -/
  enter :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {row tab sink link : Word} {s : State},
    Held p H layout S s.mem [] s.mem → Linked p S.I S.start (here, code) →
      Runs here (S.sp + word 160) S.g s → s.regs 1 = link → s.regs 10 = tab → s.regs 11 = sink →
      s.regs 14 = row →
    CheckedArrives p s fun u => Runs (here + 62) S.sp S.g u ∧
      Held p H layout S s.mem (saved row tab sink link) u.mem
  /-- It asks the pool for a buffer. The header of the slice goes to the offset 128. -/
  ask :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {row tab sink link : Word} {s : State},
    Held p H layout S s.mem (saved row tab sink link) s.mem → Linked p S.I S.start (here, code) →
      Linked p S.I S.start (btcdRV64SelectRecvTrampolineBase, btcdRV64SelectRecvTrampoline) →
      Runs (here + 62) S.sp S.g s →
      Span (fun x => p.readable x ∧ S.I x) btcdRV64BinarySerializer 8 →
    CheckedArrives p s fun u => ∃ m, Held p H layout S s.mem (saved row tab sink link) m ∧
      Enters btcdRV64SelectRecvBase (here + 90) S.sp S.g m u ∧ u.regs 10 = S.sp + word 128 ∧
      u.regs 11 = readLE S.start btcdRV64BinarySerializer 8
  /-- The pool had no buffer, so the routine allocates one. -/
  miss :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {row tab sink link : Word} {m : Memory}
      {s : State},
    Held p H layout S m (saved row tab sink link) s.mem → Linked p S.I S.start (here, code) →
      Linked p S.I S.start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline) →
      Runs (here + 90) S.sp S.g s → s.regs 10 &&& 255 = 0 →
    CheckedArrives p s fun u => Enters btcdRV64MakeSliceBase (here + 122) S.sp S.g s.mem u ∧
      u.regs 10 = btcdRV64ByteTypeBase ∧ u.regs 11 = 8 ∧ u.regs 12 = 8
  /-- It uses the new slice. -/
  made :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {row tab sink link : Word} {m : Memory}
      {s : State},
    Held p H layout S m (saved row tab sink link) s.mem → Linked p S.I S.start (here, code) →
      Runs (here + 122) S.sp S.g s →
    CheckedArrives p s fun u => Runs (here + 126) S.sp S.g u ∧ u.regs 5 = s.regs 10 ∧
      u.regs 6 = 8 ∧ u.mem = s.mem
  /-- It uses the slice from the pool. -/
  hit :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {row tab sink link : Word} {m : Memory}
      {s : State},
    Held p H layout S m (saved row tab sink link) s.mem → Linked p S.I S.start (here, code) →
      Runs (here + 90) S.sp S.g s → s.regs 10 &&& 255 ≠ 0 → readLE s.mem (S.sp + word 144) 8 = 8 →
    CheckedArrives p s fun u => Runs (here + 126) S.sp S.g u ∧
      u.regs 5 = readLE s.mem (S.sp + word 128) 8 ∧ u.regs 6 = 8 ∧ u.mem = s.mem
  /-- It stores the slice in its frame. -/
  store :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {b row tab sink link : Word} {s : State},
    Held p H layout S s.mem (saved row tab sink link) s.mem → Linked p S.I S.start (here, code) →
      Runs (here + 126) S.sp S.g s → s.regs 5 = b → s.regs 6 = 8 →
    CheckedArrives p s fun u => Runs (here + 140) S.sp S.g u ∧ u.regs 5 = b ∧ u.regs 6 = 8 ∧
      u.regs 16 = 8 ∧ Held p H layout S s.mem (saved row tab sink link) u.mem
  /-- It defers the return of the buffer. -/
  arm :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {b row tab sink link : Word} {s : State},
    Held p H layout S s.mem (saved row tab sink link) s.mem → Linked p S.I S.start (here, code) →
      Runs (here + 140) S.sp S.g s → s.regs 5 = b → s.regs 6 = 8 → s.regs 16 = 8 →
      Span (fun x => p.readable x ∧ S.I x) btcdRV64BinarySerializer 8 →
    CheckedArrives p s fun u => Runs (here + 178) S.sp S.g u ∧ u.regs 5 = b ∧ u.regs 6 = 8 ∧
      u.regs 16 = 8 ∧
      Held p H layout S s.mem (armed defer S.sp (readLE S.start btcdRV64BinarySerializer 8) b row
        tab sink link) u.mem
  /-- It passes its own arguments and the buffer to the function that writes the record. -/
  body :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {b row tab sink link chan : Word} {m : Memory} {s
        : State},
    Held p H layout S m (armed defer S.sp chan b row tab sink link) s.mem →
      Linked p S.I S.start (here, code) → Runs (here + 178) S.sp S.g s → s.regs 5 = b →
      s.regs 6 = 8 → s.regs 16 = 8 →
    CheckedArrives p s fun u => Enters callee (here + 198) S.sp S.g s.mem u ∧ u.regs 10 = tab ∧
      u.regs 11 = sink ∧ u.regs 14 = row ∧ u.regs 15 = b ∧ u.regs 16 = 8 ∧ u.regs 17 = 8
  /-- It keeps the results of the function that writes the record and runs the deferred one. -/
  settle :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {b row tab sink link chan : Word} {s : State},
    Held p H layout S s.mem (armed defer S.sp chan b row tab sink link) s.mem →
      Linked p S.I S.start (here, code) → Runs (here + 198) S.sp S.g s → s.regs 10 = 0 →
    CheckedArrives p s fun u => ∃ m, Held p H layout S s.mem ((72, 8, 0) :: armed defer S.sp chan
        b row tab sink link) m ∧
      Enters defer (here + 216) S.sp S.g m u ∧ u.regs 26 = S.sp + word 88
  /-- It returns the error of the function that writes the record. -/
  leave :
    ∀ {p : Permissions} {H : GoHeap} {S : Spot} {link : Word} {m : Memory} {s : State},
    Held p H layout S m [(72, 8, 0), (0, 8, link)] s.mem → Linked p S.I S.start (here, code) →
      link &&& ~~~1 = link → Runs (here + 216) S.sp S.g s →
    CheckedArrives p s fun u => Runs link (S.sp + word 160) S.g u ∧ u.regs 10 = 0 ∧ u.mem = s.mem

end BtcLean.Impl.ISA.RV64.Wire.Wrap
