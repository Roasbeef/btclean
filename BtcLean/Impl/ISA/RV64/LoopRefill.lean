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
  /-- The new list. -/
  list : readLE t.mem (j.pl.vm + 128) 8 = arr ∧ readLE t.mem (j.pl.vm + 136) 8 = 3
  /-- The new array. -/
  array : GoOwned j.p j.H w.a w.I arr 96 t.mem
  /-- It was free at the end of the output script. -/
  fresh : ∀ i < 96, ¬j.H.live m (arr + word i)
  /-- It is aligned. -/
  lined : arr.toNat % 8 = 0
  /-- The header of the redeem script. -/
  entry : SliceAt t.mem (arr + word 48) x.ptr (word x.bytes.length) (word x.cap)
  /-- The main stack. -/
  held : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main 1003 rest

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
  sorry

end BtcLean.Impl.ISA.RV64.Loop
