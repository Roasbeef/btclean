import BtcLean.Impl.ISA.LoopHeadless
import BtcLean.Impl.ISA.LoopNestedProgram

/-!
  # A version-zero program inside P2SH with a witness of any size on RV64

  Checked claims:
  * The facts on the program and on the witness need only the inputs and the last fields of the
    engine.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)

/-- The engine holds the program and the witness of the input `i`. The bytes in `I` are inputs. A
long witness does not contain the header of the main stack. -/
def Requests (j : Job) (i : Nat) (prog : Word) (program : List UInt8) (wit : Word)
    (items : List Item) (room : Nat) (I : Word → Prop) (m : Memory) : Prop :=
  WitnessHeld j.p j.pl.vm i prog program wit items room I m ∧
    Programs j.pl.vm prog program.length m ∧
    (1001 < items.length → Witnessed j.p (headless j.pl.vm I) m wit items)

variable {j : Job} {m heap : Memory} {prog wit : Word} {program : List UInt8}
  {items : List Item} {i room : Nat} {I J : Word → Prop}

/-- These facts depend only on the inputs and on the last fields of the engine. -/
theorem Requests.steady (h : Requests j i prog program wit items room I m)
    (fits : j.pl.vm.toNat + 440 ≤ 2 ^ 64) (same : ∀ x, I x → J x ∧ heap x = m x)
    (last : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) :
    Requests j i prog program wit items room J heap :=
  ⟨h.1.steady same, h.2.1.kept fits last, fun many =>
    (h.2.2 many).kept fun x mem => ⟨⟨(same x mem.1).1, mem.2⟩, (same x mem.1).2⟩⟩

end BtcLean.Impl.ISA.RV64.Loop
