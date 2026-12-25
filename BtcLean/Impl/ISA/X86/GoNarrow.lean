import BtcLean.Impl.ISA.X86.GoStage

/-!
  # A Go routine on x86-64 with fewer inputs

  A routine may read a range as an input first and write it later. From the
  first write on, the range is no longer an input. All other facts stay.

  Checked claims:
  * The frame, the owned objects and the code are still there for the smaller
    set of inputs.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)

/-- The inputs outside `n` bytes at `o`. -/
def Rest (I : Word → Prop) (o : Word) (n : Nat) (x : Word) : Prop := I x ∧ n ≤ (x - o).toNat

variable {p : Permissions} {H : GoHeap} {L : Layout} {a : StackArea} {sp g o b : Word}
  {depth cost n k : Nat} {I J : Word → Prop} {start first m : Memory} {l : Fields}
  {rs : List (Word × Nat)} {t : Word × Array (BitVec 8)}

/-- A range of inputs that misses the bytes. -/
theorem rest_span (h : Span I b k) (off : DisjointRead o n b k) : Span (Rest I o n) b k :=
  ⟨h.1, fun i hi => ⟨h.2 i hi, off i hi⟩⟩

/-- Linked code that misses the bytes. -/
theorem Linked.rest (h : Linked p I start t) (off : DisjointRead o n t.1 t.2.size) :
    Linked p (Rest I o n) start t := ⟨h.1, rest_span h.2.1 off, h.2.2⟩

/-- The frame. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.narrow (f : GoFrame p H a g I start m)
    (sub : ∀ x, J x → I x) (guard : Span J (g + 16) 8) : GoFrame p H a g J start m :=
  { f with
    guard := ⟨f.guard.1, f.guard.2.1, guard⟩
    off := fun x mem => f.off x (sub x mem)
    same := fun x mem => f.same x (sub x mem)
    safe := fun x mem => f.safe x (sub x mem) }

/-- An owned object. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.narrow (h : GoOwned p H a I o n m)
    (sub : ∀ x, J x → I x) : GoOwned p H a J o n m :=
  { h with apart := fun x mem => h.apart x (sub x mem) }

/-- The routine between two calls. -/
theorem Stage.narrow (h : Stage p H L rs sp g depth I start first l cost m)
    (sub : ∀ x, J x → I x) (guard : Span J (g + 16) 8) :
    Stage p H L rs sp g depth J start first l cost m :=
  ⟨{ h.kept with frame := h.kept.frame.narrow sub guard }, h.effect⟩

end BtcLean.Impl.ISA.X86
