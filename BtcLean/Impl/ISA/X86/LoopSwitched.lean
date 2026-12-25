import BtcLean.Impl.ISA.LoopLate
import BtcLean.Impl.ISA.LoopNext
import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.X86.LoopTail
import BtcLean.Impl.ISA.X86.LoopTurns
import BtcLean.Impl.ISA.X86.PayToHashEngine

/-!
  # What the last part of Step keeps on x86-64

  Between two scripts Step puts the next script in the tokenizer. Before that, the end of
  the script may have added inputs to the memory.

  Checked claims:
  * The old and the new inputs, the main stack and the list of scripts keep their bytes.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {w : Turn} {m heap out : Memory} {cost n : Nat} {p : Permissions} {H : GoHeap}
  {a : StackArea} {I J : Word → Prop} {rs : List (Word × Nat)} {o vm : Word}

/-- An object keeps its bytes if the changes are apart from it. -/
theorem _root_.BtcLean.Impl.ISA.GoSpent.spares (s : GoSpent H a.sp rs cost m heap)
    (own : GoOwned p H a I o n m) (apart : ∀ r ∈ rs, Apart (o, n) r) :
    ∀ x, Hits (o, n) x → heap x = m x := by
  intro x hit
  obtain ⟨i, lt, rfl⟩ := hit.offset
  refine s.kept _ (own.safe.2 i lt) fun r one => ?_
  by_contra! inside
  exact apart r one _ (hits_offset lt) inside

/-- The last part of Step changes a field of the engine only if it lies in one of
its ranges. -/
theorem switch_apart (fits : vm.toNat + 440 ≤ 2 ^ 64) {off k : Nat} (small : off + k ≤ 440)
    (free : (off + k ≤ 152 ∨ (264 ≤ off ∧ (off + k ≤ 376 ∨ 384 ≤ off)))) :
    ∀ r ∈ switchWords vm, Apart (vm + word off, k) r := by
  intro r one
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl | rfl
  · exact field_apart fits off k 152 16 (by omega) (by omega)
  · exact field_apart fits off k 168 8 (by omega) (by omega)
  · exact field_apart fits off k 176 88 (by omega) (by omega)
  · exact field_apart fits off k 376 8 (by omega) (by omega)

/-- The engine for the last part of Step when some new bytes become inputs. -/
theorem Board.joined {E : Segwit.Fields} {g : Word} {k : Nat}
    (B : Board p H ⟨a.sp - word 248, a.depth - 248, turnLayout.top⟩ I heap vm E)
    (f : GoFrame p H a g (fun x => I x ∨ J x) heap heap) (deep : 248 ≤ a.depth) (top : 64 ≤ a.top)
    (own : ∀ r ∈ switchWords vm, GoOwned p H a I r.1 r.2 m) (grown : H.Grown k m heap)
    (fresh : ∀ x, J x → ¬H.live m x) :
    Board p H ⟨a.sp - word 248, a.depth - 248, turnLayout.top⟩ (fun x => I x ∨ J x) heap vm E :=
  { B with
    own := fun r mem => (owned_joined (own r mem) grown fresh).callee (k := 248) f
      (by omega) (by change 312 ≤ _; omega) }

/-- What survives the last part of Step. The bytes `J` became inputs after the end of the
script. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.switched (h : Ready (j.under 256) w m)
    (first : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap)
    (fresh : ∀ y, J y → j.H.live heap y ∧ ¬j.H.live m y)
    (last : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 heap out) :
    (∀ y, w.I y ∨ J y → out y = heap y) ∧
      (∀ items, Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main 1003 items →
        Stacked j.p w.I out (j.pl.vm + 296) j.pl.main 1003 items) ∧
      readLE out (j.pl.vm + 128) 8 = readLE heap (j.pl.vm + 128) 8 ∧
      readLE out (j.pl.vm + 136) 8 = readLE heap (j.pl.vm + 136) 8 := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap :=
    h.stretch_joined (turn_spent (w := w) first) fresh
  have own {r : Word × Nat} (one : GoOwned j.p j.H w.a w.I r.1 r.2 m) :
      GoOwned j.p j.H w.a (fun y => w.I y ∨ J y) r.1 r.2 heap :=
    owned_joined one first.grown fun y new => (fresh y new).2
  have later : ∀ y, w.I y ∨ J y → out y = heap y :=
    (last.frame frame fun y mem r one =>
      (own (switch_own (j := j.under 256) h r one)).apart y mem).same
  have fits := e.read.1
  have whole : GoOwned j.p j.H w.a w.I j.pl.main (24 * 1003) m :=
    h.holds.owned (j.pl.main, 24 * 1003) (List.mem_of_getElem? (i := 5) rfl)
  have held : ∀ y, Hits (j.pl.vm + word 296, 8) y → out y = heap y :=
    last.spares (own (r := (_, _)) (h.holds.owned (j.pl.vm + word 296, 8)
      (List.mem_of_getElem? (i := 1) rfl))) (switch_apart fits (by decide) (by decide))
  have calm : ∀ y, Hits (j.pl.main, 24 * 1003) y → out y = heap y := by
    refine last.spares (own (r := (_, _)) whole) fun r one y hit other => ?_
    have clear : ∀ y, Hits (j.pl.vm, 440) y → ¬Hits (j.pl.main, 24 * 1003) y := fun y hit bad => by
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact absurd bad (Nat.not_lt.mpr (h.holds.rows_engine i lt))
    refine clear y ?_ hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl | rfl
    · exact Part.at_ (s := (j.pl.vm, 440)) (word 152) 16
        (show (word 152).toNat + 16 ≤ 440 by decide) y other
    · exact Part.at_ (s := (j.pl.vm, 440)) (word 168) 8
        (show (word 168).toNat + 8 ≤ 440 by decide) y other
    · exact Part.at_ (s := (j.pl.vm, 440)) (word 176) 88
        (show (word 176).toNat + 88 ≤ 440 by decide) y other
    · exact Part.at_ (s := (j.pl.vm, 440)) (word 376) 8
        (show (word 376).toNat + 8 ≤ 440 by decide) y other
  refine ⟨later, fun items st => stacked_kept st (fun y mem => ⟨mem, later y (.inl mem)⟩)
    (read_first held (e.read.field 296 8 (by decide)).1 le_rfl) calm whole.read.1, ?_⟩
  have piece : GoOwned j.p j.H w.a w.I (j.pl.vm + word 128) 24 m := by
    have := owned_part (h.holds.still (j.pl.vm + 128, 40) (.head _)) (off := 0) (k := 24)
      (show 0 + 24 ≤ 40 by decide)
    rwa [show (j.pl.vm + 128, 40).1 + word 0 = j.pl.vm + word 128 from BitVec.add_zero _] at this
  have list := last.spares (own (r := (_, _)) piece)
    (switch_apart fits (off := 128) (k := 24) (by decide) (by decide))
  have small := (e.read.field 128 24 (by decide)).1
  refine ⟨read_first list small (show 8 ≤ 24 by decide), ?_⟩
  have := read_part list small (off := 8) (k := 8) (show 8 + 8 ≤ 24 by decide)
  rwa [BitVec.add_assoc] at this

end BtcLean.Impl.ISA.X86.Loop
