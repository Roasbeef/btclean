import BtcLean.Impl.ISA.RV64.GoConcatReply
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The concatenation of four strings

  btcd joins four strings for the message of some script errors. The registers
  x11 to x17 and x8 hold the four strings. The runtime allocates the result, so
  its address stays open here.

  Checked claim: a run that reaches the concatenation of four strings with enough
  room continues from every admitted return.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages

/-- The number of bytes of the four strings. -/
def fourSize (r : Nat → Word) : Nat :=
  (r 12).toNat + (r 14).toNat + (r 16).toNat + (r 8).toNat

/-- The entry condition of the concatenation of four strings without a
temporary buffer. -/
def FourCall (p : Permissions) (s : State) : Prop :=
  s.pc = btcdRV64ConcatString4Base ∧
    Mapped btcdRV64ConcatString4Base btcdRV64ConcatString4 s.mem ∧
    s.regs 1 &&& ~~~1 = s.regs 1 ∧ s.regs 10 = 0 ∧
    Span p.readable (s.regs 11) (s.regs 12).toNat ∧
    Span p.readable (s.regs 13) (s.regs 14).toNat ∧
    Span p.readable (s.regs 15) (s.regs 16).toNat ∧
    Span p.readable (s.regs 17) (s.regs 8).toNat

/-- The return state. The callee may use its nine argument slots. -/
def FourReply (H : GoHeap) (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧
    H.Grown (H.charge (fourSize s.regs)) s.mem t.mem ∧
    ∀ x, H.Safe (s.regs 2) s.mem x → 72 ≤ (x - (s.regs 2 + 8)).toNat → t.mem x = s.mem x

/-- The runtime joins four strings in new memory. -/
structure JoinsFour (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, FourCall p s → H.charge (fourSize s.regs) ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, FourCall p s → H.charge (fourSize s.regs) ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns to the caller. -/
  effect : ∀ s t, FourCall p s → lib.reply s t → FourReply H s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

/-- A run at the entry of the concatenation continues from every return. -/
theorem JoinsFour.enter (joins : JoinsFour p lib H) (call : FourCall p s)
    (room : H.charge (fourSize s.regs) ≤ H.room s.mem)
    (next : ∀ t, FourReply H s t → Served p lib post t) : Served p lib post s :=
  .call (joins.ready s call room) (joins.some s call room) fun t reply =>
    next t (joins.effect s t call reply)

end BtcLean.Impl.ISA.RV64
