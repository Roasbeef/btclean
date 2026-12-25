import BtcLean.Impl.ISA.X86.BuildWitnessCall

/-!
  # The three witness errors of btcd's buildWitnessProgram on x86-64

  The witness rule refuses a spend in three cases that buildWitnessProgram finds. In
  each case the function builds an error of three words on its stack, and the runtime
  copies it. The copy goes to NewEngine.

  Checked claims:
  * After the copy, the function returns the error interface and the pointer to the
    copy.
  * The return keeps the caller's state and all protected bytes outside the frame.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 32768

/-- Why buildWitnessProgram refuses a spend. -/
inductive Refusal where
  /-- There is a witness, but no script is a witness program. -/
  | unexpected
  /-- The locking script is a witness program, and the input script is not empty. -/
  | malleated
  /-- The redeem script is a witness program, and the input script is not its canonical
  push. -/
  | wrapped

namespace Refusal

/-- btcd's number of the error. -/
def code : Refusal → Word
  | unexpected => 63
  | malleated => 53
  | wrapped => 54

/-- The linked address of the message. -/
def text : Refusal → Word
  | unexpected => 0xad21c8
  | malleated => 0xadf9ef
  | wrapped => 0xadf36c

/-- The length of the message. -/
def size : Refusal → Word
  | unexpected => 40
  | malleated => 58
  | wrapped => 57

/-- Where the runtime returns to, as an offset in the function. -/
def back : Refusal → Word
  | unexpected => 565
  | malleated => 182
  | wrapped => 479

end Refusal

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {bytes : List UInt8}
  {sp vm data bp g fs b : Word} {n : Nat} {s t start : State} {protect : Word → Prop}
  {respond : State → Option State} {k : Refusal}

/-- The request to copy the error `k`. The saved base pointer and the return address
are still in the frame. -/
def Asks (k : Refusal) (m : Memory) (sp fs g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = errorType btcdAMD64ErrorITab ∧
  s.regs 3 = sp + 64 ∧ Framed m s.mem sp 161 ∧
  readLE s.mem sp 8 = btcdAMD64BuildWitnessProgramBase + k.back ∧
  readLE s.mem (sp + 88) 8 = readLE m (sp + 88) 8 ∧
  readLE s.mem (sp + 96) 8 = readLE m (sp + 96) 8 ∧
  Spend.ErrorAt s.mem (sp + 64) k.code k.text k.size

/-- The function returns to NewEngine with the error table and a pointer to a copy of
the error `k`. Its stack area has `n` bytes at `b`. -/
def Refused (k : Refusal) (p : Permissions) (protect : Word → Prop) (sp b : Word) (n : Nat)
    (s t : State) : Prop :=
  t.pc = btcdAMD64NewEngineBase + 1707 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧
  t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 3) k.code k.text k.size ∧
  Preserved protect b n s.mem t.mem ∧
  DisjointRead (frame sp) 296 (t.regs 3) 24 ∧
  Tokenizer.Storage protect (fun a => a.toNat < 2 ^ 47 ∧ p.readable a) (t.regs 3) 24

/-- A checked run with one answer of the runtime and with a last RET. -/
def ViaRefused (k : Refusal) (p : Permissions) (protect : Word → Prop)
    (respond : State → Option State) (s t : State) : Prop :=
  ∃ before, Execute.ViaConversion p protect respond (btcdAMD64BuildWitnessProgramBase + k.back)
      k.code k.text k.size s before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t

/-- After the answer of the runtime, the function returns the pointer to the copy. -/
private theorem leaveRefused (k : Refusal)
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (stack : r 4 = sp + 8)
    (saved : readLE m (sp + 88) 8 = bp)
    (dest : readLE m (sp + 96) 8 = btcdAMD64NewEngineBase + 1707) :
    RunToRet (some p) ⟨btcdAMD64BuildWitnessProgramBase + k.back, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1707 ∧ t.regs 4 = sp + 104 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0 ∧ t.mem = m) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64BuildWitnessProgramBase
        btcdAMD64BuildWitnessProgram.size) := Need.some.mpr ex
  have target : (readLE m (sp + 96) 8).toNat < 2 ^ 47 := by rw [dest]; decide
  cases k
  all_goals
    dsimp only [Refusal.back]
    x86_block mapped
    simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, dest, rfl, saved⟩

/-- When the function has asked for a copy of the error, the runtime answers, and the
function returns the copy to NewEngine. -/
theorem Asks.finish {call : State}
    (req : Asks k heap (frame sp) s.fsBase (s.regs 14) call)
    (env : Setup p protect s.mem sp (s.regs 14) vm data bytes)
    (runtime : NewEngine.Runtime p respond protect start) (run : CheckedTrace p start call)
    (framed : Preserved protect b n s.mem heap)
    (inside : ∀ a j, DisjointRead b n a j → DisjointRead (frame sp) 161 a j)
    (base : readLE heap (frame sp + 88) 8 = s.regs 5)
    (address : readLE heap (frame sp + 96) 8 = btcdAMD64NewEngineBase + 1707)
    (build : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram heap)
    (box : Mapped btcdAMD64ConvTBase btcdAMD64ConvT heap)
    (table : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab heap) :
    ∃ t, ViaRefused k p protect respond start t ∧ Refused k p protect sp b n s t := by
  obtain ⟨pc, top, thread, seg, lo, hi, ty, arg, localFrame, dest, bp', ra', fields⟩ := req
  have mapped := localFrame.mapped (textAway env.write env.convert) box
  have read : UserSpan p.readable (call.regs 3) 24 := by
    rw [arg]
    exact Spend.xSlot env.read (by decide)
  have slot : UserSpan p.readable (call.regs 4) 8 := by
    rw [top]
    simpa using env.read.field 0 8 (by decide)
  obtain ⟨back, reply, abi, copy⟩ := runtime call run pc mapped ty read slot lo hi
  rw [← top] at dest
  rw [← arg] at fields
  have value := copy.fields fields
  have path : Execute.ViaConversion p protect respond
      (btcdAMD64BuildWitnessProgramBase + k.back) k.code k.text k.size start back :=
    ⟨call, back, run, pc, mapped, env.convert, dest, slot, ty, read, fields,
      reply, abi, copy, .refl⟩
  obtain ⟨addr, stack, _, g, tls, low, high, keep⟩ := abi
  rw [dest] at addr
  rw [top] at stack
  have image := keep.mapped env.code (localFrame.mapped (textAway env.write env.method) build)
  have oldBp := keep.read (env.saved.field 0 8 (by decide))
  have oldLink := keep.read (env.saved.field 8 8 (by decide))
  rw [BitVec.add_zero] at oldBp
  rw [BitVec.add_assoc] at oldLink
  have leaveRun := leaveRefused k (f := back.flags) (fs := back.fsBase) image env.method env.read
    stack (oldBp.trans (bp'.trans base)) (oldLink.trans (ra'.trans address))
  have same : (⟨btcdAMD64BuildWitnessProgramBase + k.back, back.regs, back.flags, back.mem,
      back.fsBase⟩ : State) = back := by rw [← addr]
  rw [same] at leaveRun
  obtain ⟨before, t, trace, ret, last, pc', rsp, rbp, g', fs', l, h, err, obj, mem⟩ := leaveRun
  have restore : frame sp + 104 = sp + 8 :=
    (BitVec.add_assoc (frame sp) 96 8).symm.trans (congrArg (· + 8) (link sp))
  refine ⟨t, ⟨before, path.append trace, ret, last⟩, pc', rsp.trans restore, rbp,
    g'.trans (g.trans thread), fs'.trans (tls.trans seg), l.trans (low.trans lo),
    h.trans (high.trans hi), err, ?_⟩
  rw [mem, obj]
  have clear := copy.2.2.1
  rw [top] at clear
  exact ⟨copy.1.1, keep.mapped env.itab (localFrame.mapped env.tableAway table), value,
    fun x j alive gap => (keep.read alive).trans
      ((localFrame _ _ (inside x j gap)).trans (framed x j alive gap)), clear, copy.1⟩

end BtcLean.Impl.ISA.X86.BuildWitness
