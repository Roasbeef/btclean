import BtcLean.Impl.ISA.RV64.LoopLonger

/-!
  # Step restores the saved stack on RV64

  The redeem script runs on the items below it in the saved stack. Step passes
  them to setStack.

  Checked claims:
  * Afterwards the main stack holds these items, for any stack before.
  * The new list of scripts is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground spots)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SavedStack (front setStack_any)
open BtcLean.Impl.ISA.RV64.ScriptHash (restored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back q arr : Word}
  {x : Item} {rest : List Item} {cost k : Nat}

/-- Step is ready to choose the redeem script. -/
structure Refilled (j : Job) (w : Turn) (back link q : Word) (x : Item) (rest : List Item)
    (cost : Nat) (m : Memory) (arr : Word) (t : State) : Prop where
  /-- The place where all cases of Step meet. -/
  pc : t.pc = btcdRV64EngineStepBase + word 814
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp - word 256
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The engine. -/
  self : t.regs 5 = j.pl.vm
  /-- What Step needs later. -/
  middle : Middle j w back link q (x :: rest) cost m t.mem
  /-- The new list. It has space for one more script. -/
  list : readLE t.mem (j.pl.vm + 128) 8 = arr ∧ readLE t.mem (j.pl.vm + 136) 8 = 3 ∧
    readLE t.mem (j.pl.vm + 144) 8 = 4
  /-- The new array. -/
  array : GoOwned j.p j.H w.a w.I arr 96 t.mem
  /-- It was free at the end of the output script. -/
  fresh : ∀ i < 96, ¬j.H.live m (arr + word i)
  /-- It is aligned. -/
  lined : arr.toNat % 8 = 0
  /-- The header of the redeem script. -/
  entry : SliceAt t.mem (arr + word 48) x.ptr (word x.bytes.length) (word x.cap)
  /-- The main stack. -/
  held : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows rest

/-- The words of the main stack are apart from the header of the list. -/
theorem Middle.list_kept {items : List Item} {out : Memory} {more : Nat}
    (M : Middle j w back link q items cost m heap)
    (up : GoSpent j.H w.a.sp [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] more heap out) :
    ∀ y, Hits (j.pl.vm + 128, 24) y → out y = heap y := by
  intro y hit
  have own := (M.ready.late_own (j.pl.vm + 128, 24) (.head _)).after M.spent.grown
  have safe : j.H.Safe w.a.sp heap y := by
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact own.safe.2 o lt
  refine up.kept _ safe fun p one => ?_
  by_contra! inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact field_apart M.ready.holds.engine.read.1 128 24 296 8 (by decide) (by decide) _ hit inside
  · have wide : Hits (j.pl.vm + 128, 40) y :=
      Part.head (a := j.pl.vm + 128) (k := 24) (n := 40) (by decide) _ hit
    exact M.ready.holds.clear (j.pl.vm + 128, 40) (.head _) (j.pl.main, 24 * j.pl.rows)
      (List.mem_of_getElem? (i := 5) rfl) _ wide inside

/-- They are apart from an array that was free at the end of the output script. -/
theorem Middle.array_kept {items : List Item} {out : Memory} {more size o n : Nat}
    (M : Middle j w back link q items cost m heap)
    (up : GoSpent j.H w.a.sp [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] more heap out)
    (array : GoOwned j.p j.H w.a w.I arr size heap) (fresh : ∀ i < size, ¬j.H.live m (arr + word i))
    (inner : o + n ≤ size) : readLE out (arr + word o) n = readLE heap (arr + word o) n :=
  up.read (array.safe.field o n inner) fun p one =>
    ((M.ready.late_own p (.tail _ one)).miss fresh).flip.field o n inner

/-- The new entry of the list survives with its bytes. -/
theorem entry_kept {out : Memory} {data len cap : Word}
    (same : ∀ o n, o + n ≤ 96 → readLE out (arr + word o) n = readLE heap (arr + word o) n)
    (entry : SliceAt heap (arr + word 48) data len cap) :
    SliceAt out (arr + word 48) data len cap := by
  have at_ (o : Nat) (le : 48 + o + 8 ≤ 96) :
      readLE out (arr + word 48 + word o) 8 = readLE heap (arr + word 48 + word o) 8 := by
    have := same (48 + o) 8 le
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact ⟨(at_ 0 (by decide)).trans entry.1, (at_ 8 (by decide)).trans entry.2.1,
    (at_ 16 (by decide)).trans entry.2.2⟩

/-- From the call of setStack to the place where all cases of Step meet. -/
theorem Longer.refills {t0 : State} (h : Longer j w back link q x rest cost m heap arr t0)
    (code : ∀ v m, j.extra v.I m → RedeemCode (ground j v m) lib) (need : 304 ≤ j.need)
    (count : readLE t0.mem (j.pl.vm + 296) 8 = word k) (old : k ≤ 1000)
    (room : j.H.charge 24 ≤ j.H.room t0.mem) :
    Served j.p lib (Refilled j w back link q x rest
      (cost + j.H.charge 96 + j.H.charge 24) m arr) t0 := by
  obtain ⟨pc, r, m1⟩ := t0
  obtain ⟨pc0, link0, sp0, g0, ⟨a10, a11, a12⟩, M, _, list, array, fresh, lined, entry⟩ := h
  dsimp only at pc0 link0 sp0 g0 a10 a11 a12 M list array entry count room
  subst pc0
  have same := (M.ready.stretch (turn_spent (w := w) M.spent)).1
  have extra := j.steady _ _ _ m1 M.ready.extra fun x mem => ⟨mem, same x mem⟩
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have C : RedeemCode (ground j v m1) lib := code v m1 extra
  have before : Handler.Stage (ground j v m) v.a m := M.ready.holds.stage M.ready.frame
  have stage : Handler.Stage (ground j v m1) v.a m1 :=
    before.rebase M.frames.frame same M.spent.grown
  have deep : j.need + 256 ≤ w.a.depth := M.ready.area.1
  have top := M.frames.area.2
  have few : rest.length + 1 ≤ 1000 := by simpa using M.saved.stack.2.1
  have rows : Span (Multisig.Seen j.p w.I) q (24 * rest.length) :=
    front M.saved.rows (by rw [List.length_cons]; omega)
  refine (setStack_any (G := ground j v m1) (k := k) (link := btcdRV64EngineStepBase + 652)
    (stage.callee (k := 256) (d := w.a.depth - 256) (top := 296)
      (by change _ ≤ w.a.depth; omega) (by change _ ≤ 256 + w.a.top; omega) rfl) C.refill
    (by change 304 ≤ w.a.depth - 256; omega) (by change 32 ≤ 296; decide) link0 (by decide) sp0 g0
    a10 a11 a12 count old (by omega) ⟨rows.mono fun _ s => s.2, rows.mono fun _ s => s.1,
      M.saved.lined⟩ room).bind fun ⟨pc1, r1, m2⟩ R => ?_
  obtain ⟨pc1, sp1, g1, spent1, count1, placed⟩ := R
  dsimp only at pc1 sp1 g1 spent1 count1 placed
  subst pc1
  have inner : GoSpent j.H (w.a.sp - word 256)
      (slots (w.a.sp - word 256) :: [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)])
      (j.H.charge 24)
      m1 m2 := GoSpent.mono spent1 fun p mem => by
    simp only [spots, List.mem_cons, List.not_mem_nil, or_false] at mem
    have zero (y : Word) : y = y + word 0 := (BitVec.add_zero y).symm
    rcases mem with rfl | rfl | rfl
    · exact ⟨_, .head _, 0, zero _, show 0 + 24 ≤ 40 by decide⟩
    · exact ⟨_, .tail _ (.head _), 0, zero _, le_rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), 0, zero _, (Nat.zero_add _).le⟩
  have M2 := M.called inner fun p mem => .tail _ mem
  have up := spent_up M.frames.frame (by decide) M.frames.area.1 inner
  have listed := M.list_kept up
  have small := (M.ready.late_own _ (.head _)).read.1
  have same2 : ∀ y, w.I y → m2 y = m1 y := fun y mem =>
    up.kept y (M.frames.frame.safe y mem) fun p one =>
      (M.ready.late_own p (.tail _ one)).apart y mem
  refine Served.block (restored M2.frames.step.2.2 M2.frames.step.1 M2.frames.spans.1
    M2.frames.spans.2.2 sp1 M2.keeps.2.2) fun ⟨pc2, r2, m3⟩ ⟨pc2, sp2, g2, self2, mem2⟩ => ?_
  dsimp only at pc2 sp2 g2 self2 mem2
  subst mem2
  refine .done ⟨pc2, sp2, g2.trans g1, self2, M2, ⟨?_, ?_, ?_⟩, array.after up.grown, fresh, lined,
    entry_kept (fun o n => M.array_kept up array fresh) entry, ?_⟩
  · exact (read_first listed small (by decide)).trans list.1
  · have := read_part listed small (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans list.2.1
  · have := read_part listed small (off := 16) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans list.2.2
  · obtain ⟨_, _, rows, items⟩ := M.saved.stack
    exact ⟨count1, (by omega : rest.length ≤ 1003).trans M.ready.holds.engine.wide.1, rows.2.copied
      placed,
      fun y mem => item_kept (items y (.tail _ mem)) fun z one => ⟨one, same2 z one⟩⟩

end BtcLean.Impl.ISA.RV64.Loop
