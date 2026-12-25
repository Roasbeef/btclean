import BtcLean.Impl.ISA.LoopCursor
import BtcLean.Impl.ISA.MultisigFilled
import BtcLean.Impl.ISA.X86.CheckNeeds
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.MultisigShort
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # The facts of the script loop at the entry of btcd's x86-64 opcodeCheckMultiSig

  The loop describes the memory by the state of the Script rule, and the proof
  of the opcode has a list of inputs that stay the same. All bytes that the
  opcode may not change are inputs here, so this also covers the items of the
  main stack.

  Checked claims:
  * The facts of the loop give the premises of the opcode for a stack of any
    depth.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Call Item Stock blank)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {ctx : SpendContext}
  {d fee shaFee checkFee askFee wireFee index : Nat} {items : List Item} {s : State}

/-- The stack area of the call. -/
abbrev callArea (j : Job) (v : Visit) : StackArea := ⟨v.a.sp, j.need, 48⟩

/-- The frame of the opcode with the stack below it. -/
abbrev frameArea (j : Job) (v : Visit) : StackArea :=
  ⟨v.a.sp - word 592, j.need - 592, layout.top⟩

/-- The call without its operands. -/
abbrev entryCall (j : Job) (v : Visit) (m : Memory) : Call :=
  ⟨v.g, readLE m v.a.sp 8, 0, j.pl.vm, j.pl.main, 0, v.st.opCount,
    decide (j.ctx.sigVersion = .witnessV0), blank, [], blank, [], blank⟩

/-- The opcode may write the two counters. No kept byte lies there. -/
theorem visit_lent (given : Given j v m) : ∀ q ∈ gaps j.pl.vm,
    GoOwned j.p j.H (callArea j v) (kept j v m) q.1 q.2 m := by
  intro q one
  have fits : 48 ≤ v.a.top := given.area.2.ge
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    (given.holds.owned r (List.mem_of_getElem? eq)).enter given.frame given.area.1 fits
  have own1 : GoOwned j.p j.H (callArea j v) v.I q.1 q.2 m := by
    simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact own 1 (r := (j.pl.vm + 296, 8)) rfl
    exact own 4 (r := (j.pl.vm + 376, 8)) rfl
  exact { own1 with apart := fun x mem => mem.2.2 q one }

/-- The entry of the opcode with the larger set of inputs. -/
theorem visit_enter (given : Given j v s.mem) (stack : s.regs 4 = v.a.sp) (thread : s.regs 14 = v.g)
    (e : GoEnter j.p j.H j.need 48 here btcdAMD64OpCheckMultiSig v.I s.mem s) :
    GoEnter j.p j.H j.need 48 here btcdAMD64OpCheckMultiSig (kept j v s.mem) s.mem s :=
  { e with
    frame := by
      rw [stack, thread]
      exact (spared_frame given.frame (input_out given)).enter given.area.1 given.area.2.ge }

/-- The items of the loop are the operands. -/
theorem visit_stock (given : Given j v m) (deep : 592 ≤ j.need)
    (loaded : Handler.Items (Handler.ground j v m) items m) (few : items.length ≤ 1000) :
    Stock j.p j.H (frameArea j v) v.I (kept j v m) (entryCall j v m) m items where
  stage := given.stage.callee (k := 592) (d := j.need - 592) (top := 640)
    (by have := given.area.1; omega) (by have := given.area.2; omega) rfl
  loaded := loaded
  few := few
  wide := input_kept given
  rows := by simpa [word] using (given.holds.rows_spared).field 0 (24 * 1000) (by decide)

/-- The engine. -/
theorem visit_base (given : Given j v m) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (bare : ¬Bare v.op) :
    Base j.p (kept j v m) (entryCall j v m) m where
  engine := given.holds.engine.read
  fixed := by
    refine ⟨?_, given.holds.engine_spared (off := 304) (n := 72) given.frame (by decide)
      (by decide), given.holds.engine_spared (off := 384) (n := 56) given.frame (by decide)
      (by decide)⟩
    simpa [word] using given.holds.engine_spared (off := 0) (n := 296) given.frame (by decide)
      (by decide)
  lax := given.holds.engine.lax.1
  mode := by
    have mode := given.mode
    unfold ISA.Multisig.Mode
    cases kind : j.ctx.sigVersion with
    | base =>
      rw [kind] at mode
      rw [show (entryCall j v m).witness = false by simp [kind]]
      exact mode.2.resolve_right bare
    | witnessV0 =>
      rw [kind] at mode
      rw [show (entryCall j v m).witness = true by simp [kind]]
      exact mode.2
    | tapscript => exact absurd kind ecdsa
  tap := by
    have mode := given.mode
    cases kind : j.ctx.sigVersion with
    | tapscript => exact absurd kind ecdsa
    | _ => rw [kind] at mode; exact given.holds.engine.tap.trans mode.1
  header := given.holds.engine.main

/-- The call uses the rules of the loop. -/
theorem entry_version (ecdsa : j.ctx.sigVersion ≠ .tapscript) :
    (entryCall j v m).version = j.ctx.sigVersion := by
  unfold Call.version
  by_cases segwit : j.ctx.sigVersion = .witnessV0
  · simp [segwit]
  have base : j.ctx.sigVersion = .base := by
    cases kind : j.ctx.sigVersion with
    | base => rfl
    | witnessV0 => exact absurd kind segwit
    | tapscript => exact absurd kind ecdsa
  simp [base]

/-- The opcode has not done anything yet. -/
theorem visit_entry (given : Given j v s.mem) (deep : 592 ≤ j.need)
    (stack : s.regs 4 = v.a.sp) (thread : s.regs 14 = v.g)
    (e : GoEnter j.p j.H j.need 48 here btcdAMD64OpCheckMultiSig v.I s.mem s)
    (loaded : Handler.Items (Handler.ground j v s.mem) items s.mem) :
    Paused j.p j.H (kept j v s.mem) (v.a.sp - word 592) (j.need - 592) (entryCall j v s.mem)
      s.mem s.mem items.length v.st.opCount 0 [(592, 8, readLE s.mem v.a.sp 8)] s.mem := by
  have e1 := visit_enter given stack thread e
  obtain ⟨sp, down, -, b, -⟩ := Stage.place (L := layout) (d := j.need - 592)
    (rs := gaps j.pl.vm) e1 (by dsimp only; omega) (by decide)
  rw [stack] at down b
  rw [thread] at b
  subst down
  have fr := e1.frame
  rw [stack, thread] at fr
  exact ⟨⟨b.kept, .refl⟩, fun q mem => (visit_lent given q mem).callee (k := 592) fr
    (by dsimp only; omega) (show 640 ≤ 592 + 48 by decide), loaded.1, given.holds.count.1⟩

/-- The code of the callees that pop items. -/
theorem visit_pops
    (known : CheckGiven j.p lib j.H d fee shaFee checkFee askFee ctx j.pl.vm index v.I m) :
    PopCode j.p lib j.H d v.I m :=
  ⟨known.stack, known.image.opcode _ (by simp [texts]), known.image.opcode _ (by simp [texts])⟩

/-- The count of operations lies outside the rows of the main stack. -/
theorem visit_clear (given : Given j v m) :
    DisjointRead j.pl.main (24 * 1003) (j.pl.vm + 376) 8 :=
  (given.holds.cell_apart (i := 5) (k := 4) (by simp [cells, openWords])
    (by simp [cells, openWords]) (by decide)).reads

end BtcLean.Impl.ISA.X86.Multisig
