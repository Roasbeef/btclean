import BtcLean.Impl.ISA.RV64.ExecuteSwitchFields

/-!
  # Step returns to the loop after the unlocking script

  Checked claims:
  * The call resumes at the original loop return address with false and nil.
  * The checked path includes the counters, locking selection, tokenizer and RET.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- The complete memory effect of the script transition after DropN. -/
def switched (m : Memory) (sp vm data len cap : Word) : Memory :=
  installed (readyTemporary (switchedFields m vm) sp data len cap) sp vm

/-- When Step resumes from DropN at the end of a plain unlocking
script, it selects the nonempty locking script and returns false
and nil to the loop with the new tokenizer installed. -/
theorem SwitchInputs.run
    (inputs : SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) t.mem)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27)
    (env : Setup p live old m) (images : Images p live old m)
    (layout : ReadLayout p (base old) vm (r 27) (r 10) pk)
    (kept : Preserved live old 296 m t.mem)
    (engine : Allocated p live old vm 440)
    (array : Allocated p (withObject live vm 440) old pair 48)
    (calls : SavedCalls t.mem (base old) vm ra)
    (plain : Plain t.mem vm 0) (nonzero : r 11 ≠ 0) :
    Returns p t (fun back =>
      back.pc = btcdRV64ExecuteLoopBase + 40 ∧ back.regs 2 = base old + 256 ∧
      back.regs 27 = r 27 ∧ back.regs 10 = 0 ∧ back.regs 11 = 0 ∧ back.regs 12 = 0 ∧
      back.mem = switched t.mem (base old) vm (r 10) (r 11) (r 12)) := by
  obtain ⟨loc, rs, heap⟩ := t
  dsimp only at pc top thread inputs calls kept plain
  subst loc
  have method := images.method.after kept
  have safe := engine.apart method.2.2.1
  have apart := layout.apart.flip
  obtain ⟨⟨pc, a, out⟩, select, dest, rsp, tg, x, y, z, data, len, cap, mem⟩ :=
    selectNext method.1 method.2.1 safe layout.read layout.aligned layout.engine engine.2.1
      layout.align top calls.2.2.1 plain inputs.zero inputs.ptr inputs.locking nonzero
      (array.apart engine.protectedSpan).flip array.1.2.1 array.2.2.1
  dsimp only at dest rsp tg x y z data len cap mem
  subst pc out
  have changes := switchedFields_framed heap vm
  have saved := (changes _ _ (apart.field 248 8 (by decide))).trans inputs.saved
  have disabled := (changes _ _ (engine.apart env.protectedFlag)).trans (env.after kept).disabled
  obtain ⟨⟨pc, b, out⟩, switch, done, sp', g', mem⟩ :=
    placeLocking (select.mapped method.1 method.2.1.2) layout.method safe layout.methodAway
      layout.read layout.write layout.aligned engine.2.1 layout.align layout.flag
      layout.barrier disabled apart rsp saved x y z
  dsimp only at done sp' g' mem
  rw [data, len, cap] at mem
  subst pc out
  have link : DataAccess p.readable (base old) 8 :=
    ⟨layout.aligned, by simpa using layout.read.field 0 8 (by decide)⟩
  have stack : DisjointRead vm 440 (base old) 8 := by
    simpa using apart.field 0 8 (by decide)
  have localFrame : DisjointRead (base old + 120) 88 (base old) 8 := by
    simpa using DisjointRead.atOffsets (base old) (dst := 120) (src := 0)
      (width := 88) (count := 8) (by decide)
  have linkWord : readLE (switched heap (base old) vm (r 10) (r 11) (r 12)) (base old) 8 =
      btcdRV64ExecuteLoopBase + 40 :=
    (installed_framed _ _ _ _ _ stack).trans ((readyTemporary_framed _ _ _ _ _ _ _ localFrame).trans
      ((changes _ _ stack).trans (by simpa using calls.1)))
  obtain ⟨before, back, last, decoded, ret, pc, stack', g, same, flag, nil, none⟩ :=
    leaveMore (switch.mapped (select.mapped method.1 method.2.1.2) method.2.1.2)
      layout.method sp' linkWord (by decide) link
  exact ⟨before, back, (select.trans switch).trans last, decoded, ret, pc, stack',
    g.trans (g'.trans (tg.trans thread)), flag, nil, none, same⟩

end BtcLean.Impl.ISA.RV64.Execute
