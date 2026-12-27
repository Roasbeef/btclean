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

/-- An object stays writable when bytes outside of it become inputs. -/
theorem owned_apart {o : Word} (h : GoOwned p H a I o n m) (grown : H.Grown cost m heap)
    (clear : ∀ x, J x → ¬Hits (o, n) x) : GoOwned p H a (fun x => I x ∨ J x) o n heap :=
  { h.after grown with
    apart := fun x mem => mem.elim (h.apart x) fun new => Nat.le_of_not_lt (clear x new) }

/-- Bytes that were free are in no word that the loop owns. -/
theorem fresh_clear (h : Ready j w m) (free : ∀ x, J x → ¬j.H.live m x) :
    ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨ r ∈ cells j.pl w.conds w.room j.ctx.sigVersion →
      ¬Hits r x := fun x new r one hit => by
  have own : GoOwned j.p j.H w.a w.I r.1 r.2 m := one.elim (h.holds.still r) (h.holds.owned r)
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact free _ new (own.safe.2 i lt).live

/-- The ranges that the last part of Step writes are words that the loop owns. -/
theorem switch_clear {vm : Word} {j : Job} {w : Turn} (same : j.pl.vm = vm)
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x) :
    ∀ x, J x → ∀ r ∈ switchWords vm, ¬Hits r x := by
  subst same
  intro x new r one hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl | rfl
  · have part := Part.at_ (s := (j.pl.vm + 128, 40)) 24 16 (show 24 + 16 ≤ 40 by decide)
    rw [BitVec.add_assoc] at part
    exact clear x new (j.pl.vm + 128, 40) (.inl (.head _)) (part x hit)
  · exact clear x new (j.pl.vm + 168, 8) (.inr (by simp [cells, openWords])) hit
  · exact clear x new (j.pl.vm + 176, 112) (.inl (.tail _ (.head _)))
      (Part.head (a := j.pl.vm + 176) (show 88 ≤ 112 by decide) x hit)
  · exact clear x new (j.pl.vm + 376, 8) (.inr (by simp [cells, openWords])) hit

/-- The engine for the last part of Step when some new bytes become inputs. -/
theorem Board.joined {E : Segwit.Fields} {g : Word} {k : Nat}
    (B : Board p H ⟨a.sp - word 248, a.depth - 248, turnLayout.top⟩ I heap vm E)
    (f : GoFrame p H a g (fun x => I x ∨ J x) heap heap) (deep : 248 ≤ a.depth) (top : 64 ≤ a.top)
    (own : ∀ r ∈ switchWords vm, GoOwned p H a I r.1 r.2 m) (grown : H.Grown k m heap)
    (clear : ∀ x, J x → ∀ r ∈ switchWords vm, ¬Hits r x) :
    Board p H ⟨a.sp - word 248, a.depth - 248, turnLayout.top⟩ (fun x => I x ∨ J x) heap vm E :=
  { B with
    own := fun r mem => (owned_apart (own r mem) grown fun x new =>
      clear x new r mem).callee (k := 248) f
      (by omega) (by change 312 ≤ _; omega) }

/-- What survives the last part of Step. The bytes `J` became inputs after the end of the
script. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.switched (h : Ready (j.under 256) w m)
    (grown : j.H.Grown cost m heap)
    (frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap)
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x)
    (last : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 heap out) :
    (∀ y, w.I y ∨ J y → out y = heap y) ∧
      (∀ items, Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items →
        Stacked j.p w.I out (j.pl.vm + 296) j.pl.main j.pl.rows items) ∧
      readLE out (j.pl.vm + 128) 8 = readLE heap (j.pl.vm + 128) 8 ∧
      readLE out (j.pl.vm + 136) 8 = readLE heap (j.pl.vm + 136) 8 ∧
      readLE out (j.pl.vm + 144) 8 = readLE heap (j.pl.vm + 144) 8 := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have own {r : Word × Nat} (one : GoOwned j.p j.H w.a w.I r.1 r.2 m) :
      GoOwned j.p j.H w.a w.I r.1 r.2 heap := one.after grown
  have later : ∀ y, w.I y ∨ J y → out y = heap y :=
    (last.frame frame fun y mem r one =>
      (owned_apart (switch_own (j := j.under 256) h r one) grown fun x new =>
        switch_clear rfl clear x new r one).apart y mem).same
  have fits := e.read.1
  have whole : GoOwned j.p j.H w.a w.I j.pl.main (24 * j.pl.rows) m :=
    h.holds.owned (j.pl.main, 24 * j.pl.rows) (List.mem_of_getElem? (i := 5) rfl)
  have held : ∀ y, Hits (j.pl.vm + word 296, 8) y → out y = heap y :=
    last.spares (own (r := (_, _)) (h.holds.owned (j.pl.vm + word 296, 8)
      (List.mem_of_getElem? (i := 1) rfl))) (switch_apart fits (by decide) (by decide))
  have calm : ∀ y, Hits (j.pl.main, 24 * j.pl.rows) y → out y = heap y := by
    refine last.spares (own (r := (_, _)) whole) fun r one y hit other => ?_
    have clear : ∀ y, Hits (j.pl.vm, 440) y → ¬Hits (j.pl.main, 24 * j.pl.rows) y := by
      intro y hit bad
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
  have two := read_part list small (off := 8) (k := 8) (show 8 + 8 ≤ 24 by decide)
  have three := read_part list small (off := 16) (k := 8) (show 16 + 8 ≤ 24 by decide)
  rw [BitVec.add_assoc] at two three
  exact ⟨read_first list small (show 8 ≤ 24 by decide), two, three⟩

end BtcLean.Impl.ISA.X86.Loop
