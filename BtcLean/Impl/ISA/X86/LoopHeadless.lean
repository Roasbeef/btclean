import BtcLean.Impl.ISA.GoFewer
import BtcLean.Impl.ISA.X86.LoopOver
import BtcLean.Impl.ISA.X86.PayToHashEngine
import BtcLean.Impl.ISA.X86.WitnessStartRow

/-!
  # The inputs of the loop without the header of the main stack on x86-64

  For the loop, the address and the capacity of the table of the main stack are inputs. A witness
  with more than 1,000 items does not fit in this table, and verifyWitnessProgram takes a longer
  one. For this case these words are no inputs.

  Checked claims:
  * The frames, the objects and the engine keep their facts with fewer inputs.
  * Without the inputs in it, the header of the main stack is an object of the routine.
  * Execute may leave this header changed.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)

/-- The inputs `I` outside the header of the main stack. The engine is at `vm`. -/
def headless (vm : Word) (I : Word → Prop) (x : Word) : Prop := I x ∧ ¬Hits (vm + 288, 24) x

variable {p : Permissions} {H : GoHeap} {a : StackArea} {L : Layout} {vm main sp g o : Word}
  {I J : Word → Prop} {start first m heap : Memory} {depth cost n : Nat} {l E : Fields}
  {v : WitnessStart.Setup}

/-- Taking the header away twice changes nothing. -/
theorem headless_twice (x : Word) (h : headless vm I x) : headless vm (headless vm I) x := ⟨h, h.2⟩

/-- An object holds none of fewer inputs. -/
theorem owned_fewer (h : GoOwned p H a I o n m) (sub : ∀ x, J x → I x) : GoOwned p H a J o n m :=
  { h with apart := fun x mem => h.apart x (sub x mem) }

/-- The frame of a routine for fewer inputs. -/
theorem kept_fewer (h : Kept p H L sp g depth I start first l cost m) (sub : ∀ x, J x → I x)
    (guard : Span J (g + 16) 8) : Kept p H L sp g depth J start first l cost m :=
  { h with frame := h.frame.fewer sub guard }

/-- The engine for fewer inputs. -/
theorem engine_fewer (h : PayToHash.Engine p H a I m vm main E) (sub : ∀ x, J x → I x) :
    PayToHash.Engine p H a J m vm main E :=
  { h with
    own := fun r mem => owned_fewer (h.own r mem) sub
    table := owned_fewer h.table sub }

/-- The free row for fewer inputs. -/
theorem free_fewer (h : WitnessStart.Free p H a I vm main v m) (sub : ∀ x, J x → I x) :
    WitnessStart.Free p H a J vm main v m :=
  fun r mem => ⟨owned_fewer (h r mem).1 sub, (h r mem).2⟩

/-- Execute does not need the header, if the premises of the proofs do not. -/
theorem spared_header {j : Loop.Job}
    (extra : ∀ I m, j.extra I m → j.extra (headless j.pl.vm I) m) :
    Spared j [(j.pl.vm + 288, 24)] := by
  refine ⟨fun r mem => ?_, fun I m facts => ⟨_, extra I m facts, fun x mem => ⟨mem.1, ?_⟩⟩⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨288, rfl, show 288 + 24 ≤ 440 by decide⟩
  · intro r one
    obtain rfl := List.mem_singleton.mp one
    exact Nat.not_lt.mp mem.2

/-- Now the routine may change the header of the main stack. -/
theorem header_owned (h : PayToHash.Engine p H a I m vm main E) (write : Span p.writable vm 440) :
    GoOwned p H a (headless vm I) (vm + 288) 24 m where
  read := h.whole.1.field 288 24 (by decide)
  write := write.field 288 24 (by decide)
  safe := h.whole.2.1.field 288 24 (by decide)
  off := h.whole.2.2.field 288 24 (by decide)
  apart _ mem := Nat.not_lt.mp mem.2

end BtcLean.Impl.ISA.X86.Loop
