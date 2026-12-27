import BtcLean.Impl.ISA.GoFewer
import BtcLean.Impl.ISA.LoopSpread

/-!
  # The inputs of btcd's loop without the header of the main stack

  For the loop, the address and the capacity of the table of the main stack are inputs. A witness
  with more than 1,000 items may not fit in this table, and then verifyWitnessProgram takes a
  longer one. For this case these words are no inputs. This module does not depend on the
  architecture.

  Checked claims:
  * An object holds none of fewer inputs.
  * Without the inputs in it, the header of the main stack is an object of the routine.
  * If the header changes too, then the other inputs, the frame, the slice of the conditionals
    and the fields for the witness program survive.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

/-- The inputs `I` outside the header of the main stack. The engine is at `vm`. -/
def headless (vm : Word) (I : Word → Prop) (x : Word) : Prop := I x ∧ ¬Hits (vm + 288, 24) x

variable {p : Permissions} {H : GoHeap} {a : StackArea} {vm o : Word} {I J : Word → Prop}
  {j : Job} {w : Turn} {m heap : Memory} {ex : List (Word × Nat)} {cost n : Nat}

/-- Taking the header away twice changes nothing. -/
theorem headless_twice (x : Word) (h : headless vm I x) : headless vm (headless vm I) x := ⟨h, h.2⟩

/-- An object holds none of fewer inputs. -/
theorem owned_fewer (h : GoOwned p H a I o n m) (sub : ∀ x, J x → I x) : GoOwned p H a J o n m :=
  { h with apart := fun x mem => h.apart x (sub x mem) }

/-- Now the loop may change the header of the main stack. -/
theorem Primed.header_owned (h : Primed j w m) :
    GoOwned j.p j.H w.a (headless j.pl.vm w.I) (j.pl.vm + 288) 24 m := by
  have e := h.holds.engine
  have one := e.fixed (j.pl.vm + 288, 8) (by simp [fixedWords])
  have two := e.fixed (j.pl.vm + 304, 24) (by simp [fixedWords])
  have mid := h.holds.owned (j.pl.vm + 296, 8) (by simp [cells, openWords])
  have small := e.read.1
  have parts {P : Word → Prop} (a1 : ∀ x, w.I x → P x)
      (a2 : ∀ i < 8, P (j.pl.vm + 296 + BitVec.ofNat 64 i)) :
      ∀ i < 24, P (j.pl.vm + 288 + BitVec.ofNat 64 i) := by
    intro i lt
    by_cases low : i < 8
    · exact a1 _ (one.2 i low)
    by_cases high : i < 16
    · have := a2 (i - 8) (by omega)
      rwa [show j.pl.vm + 296 + BitVec.ofNat 64 (i - 8) = j.pl.vm + 288 + BitVec.ofNat 64 i by
        rw [show i = i - 8 + 8 by omega, BitVec.ofNat_add]
        simp only [Nat.add_sub_cancel]
        bv_omega] at this
    have := a1 _ (two.2 (i - 16) (by dsimp only; omega))
    rwa [show j.pl.vm + 304 + BitVec.ofNat 64 (i - 16) = j.pl.vm + 288 + BitVec.ofNat 64 i by
      rw [show i = i - 16 + 16 by omega, BitVec.ofNat_add]
      simp only [Nat.add_sub_cancel]
      bv_omega] at this
  exact {
    read := e.read.field 288 24 (by decide)
    write := e.write.field 288 24 (by decide)
    safe := ⟨(e.read.field 288 24 (by decide)).1,
      parts h.frame.safe fun i lt => mid.safe.2 i lt⟩
    off := ⟨(e.read.field 288 24 (by decide)).1, parts h.frame.off fun i lt => mid.off.2 i lt⟩
    apart := fun x mem => Nat.not_lt.mp mem.2 }

/-- What survives changes between two scripts, changes of other ranges and changes of the header
of the main stack. The bound of the stack in the goroutine is no part of the header. -/
theorem Primed.spread_header (h : Primed j w m) (E : Extra j w ex m)
    (guard : Span (headless j.pl.vm w.I) (w.g + 16) 8)
    (s : GoSpent j.H w.a.sp (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) cost m heap) :
    (∀ x, headless j.pl.vm w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap ∧
      (∀ x, Hits (j.pl.vm + 352, 24) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := by
  have top : 16 ≤ w.a.top := h.area.2
  have small := h.holds.engine.read.1
  have spare : ∀ x, headless j.pl.vm w.I x →
      Outside (ex ++ (j.pl.vm + 288, 24) :: turnWords j.pl) x := fun x mem r one => by
    rcases List.mem_append.mp one with one | one
    · exact (E r one).1.apart x mem.1
    rcases List.mem_cons.mp one with rfl | one
    · exact Nat.not_lt.mp mem.2
    rcases List.mem_append.mp (turn_stretch (w := w) one) with one | one
    · rcases List.mem_cons.mp one with rfl | one
      · exact h.frame.held.off_high (h.frame.off x mem.1) (by omega)
      · exact (h.holds.still r one).apart x mem.1
    · exact (h.holds.owned r one).apart x mem.1
  have one : (j.pl.vm + 352, 24) ∈ cells j.pl w.conds w.room j.ctx.sigVersion := by
    simp [cells, openWords]
  have after := (s.frame (h.frame.fewer (fun _ => And.left) guard) spare).rebase
  refine ⟨fun x mem => s.kept x (h.frame.safe x mem.1) (spare x mem),
    (after.protect (J := w.I) h.frame.off fun x mem => (h.frame.safe x mem).grown s.grown).fewer
      (fun _ => .inr) h.frame.guard.2.2, h.kept_apart s (.inr one) fun r mem => ?_,
    h.fields_kept s fun r mem => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact ((E r mem).2 _ (.inr one)).symm
    rcases List.mem_cons.mp mem with rfl | mem
    · exact field_apart small 352 24 288 24 (by decide) (by decide)
    · exact h.turn_apart.1 r mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.fields_apart (E r mem).1 fun q still => ((E r mem).2 q (.inl still)).symm
    rcases List.mem_cons.mp mem with rfl | mem
    · exact field_apart small 384 48 288 24 (by decide) (by decide)
    · exact h.turn_apart.2 r mem

end BtcLean.Impl.ISA.Loop
