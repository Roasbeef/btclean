import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigPopped
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigSave

/-!
  # The selected legacy CHECKSIG path on RV64

  Checked claims:
  * Absent witness state and zero flags follow from the reached engine.
  * Only bit 20 must be clear in the more general flag word.
  * The actual signature length selects the legacy handler's clearing loop.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

private theorem completedFlags (m : Memory) (vm pair script len cap : Word)
    (r : Nat → Word) (main alt : Word) :
    readLE (completed m vm pair script len cap r main alt) (vm + 0) 4 =
      ((r 15).truncate 32).zeroExtend 64 := by
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
  simpa using stacksModel_flags vm pair len r main alt

/-- The constructor's zero flags and absent witness program survive
both removals. The current engine has no Taproot state. -/
theorem CheckSigPopped.legacy (pops : CheckSigPopped sig signature key a s)
    (call : CheckSigCall m i sig h signature key z a) :
    readLE s.mem (window 0 + 392) 8 = 0 ∧ readLE s.mem (window 0 + 0) 4 = 0 ∧
    readLE s.mem (window 0 + 424) 8 = 0 := by
  obtain ⟨_, entry, _, _, _, _, _, _, ⟨_, _, _, _, success⟩, control⟩ := call
  have model := (returnedFrame success).bytes
  refine ⟨(pops.read ?_ ?_).trans (control.2.2.trans
      ((model.read 392 8 (by decide)).trans (completed_noWitness ..))),
    (pops.read ?_ ?_).trans (control.1.trans
      ((model.read 0 4 (by decide)).trans (completedFlags ..))),
    (pops.read ?_ ?_).trans entry.2.2.fields.2.2.1⟩
  all_goals apply separate <;> decide

/-- The three signature words occupy their positions in the wrapper frame. -/
def savedSignature (s : State) : Memory :=
  signatureSaved s.mem checkSigSP (s.regs 10) (s.regs 11) (s.regs 12)

/-- The saved slice and nil witness program lead to the first clear loop. -/
def LegacyReady (s t : State) : Prop :=
  CheckedTrace permissions s t ∧ t.pc = btcdRV64OpcodeCheckSigBase + 330 ∧
  t.regs 2 = checkSigSP ∧ t.regs 27 = 0x6000 ∧ t.regs 16 = window 0 ∧
  t.regs 10 = s.regs 10 ∧ t.regs 11 = s.regs 11 ∧ t.regs 12 = s.regs 12 ∧
  t.regs 5 = checkSigSP + 432 ∧ t.regs 6 = checkSigSP + 688 ∧ t.mem = savedSignature s

/-- A bounded nonempty signature selects the legacy branch after
the two pops, even if the public key has length zero. -/
theorem CheckSigPopped.selectSignatureWith {bits : Word}
    (pops : CheckSigPopped sig signature key a s)
    (code : CheckSigCode a.mem)
    (sizeSig : 0 < signature.data.length ∧ signature.data.length ≤ 520)
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (flags : readLE s.mem (window 0 + 0) 4 = bits) (clear : bits &&& 1048576 = 0)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0) :
    ∃ t, LegacyReady s t := by
  obtain ⟨pc, top, g, _, _, len, _, nil, _⟩ := pops.result
  have prog := code.handler
  obtain ⟨u, run, next, sp, thread, engine, data, size, cap, heap⟩ :=
    saveSignature (r := s.regs) (sp := checkSigSP) (vm := window 0)
      (pops.trace.mapped prog.1 prog.2.1.2) prog.2.1
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
      top nil ⟨by decide, readable (by decide)⟩ pops.saved.2.2.2.1
  rw [← pc] at run
  have keep : Framed s.mem u.mem (checkSigSP + 360) 64 :=
    heap ▸ signatureSaved_framed _ _ _ _ _
  have nz : u.regs 11 ≠ 0 := by
    obtain ⟨pos, bound⟩ := sizeSig
    rw [size, len]
    intro zero
    have eq := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat] at eq
    change _ = 0 at eq
    omega
  obtain ⟨t, choose, after, st, tg, vm, ptr, n, space, more⟩ :=
    selectVerifier (w := false) (r := u.regs)
      (CheckedTrace.mapped (pops.trace.trans run) prog.1 prog.2.1.2)
      prog.2.1 engine (readable (by decide)) (by decide)
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans program)
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans flags) clear
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans taproot) nz
  rw [← next] at choose
  rw [sp, heap] at more
  exact ⟨t, run.trans choose, after, st.trans sp, tg.trans (thread.trans g), vm,
    ptr.trans data, n.trans size, space.trans cap, more⟩

/-- When both input pushes are nonempty, the signature returned by the
second pop passes the length check on the selected legacy branch. -/
theorem CheckSigPopped.selectWith {bits : Word}
    (pops : CheckSigPopped sig signature key a s)
    (code : CheckSigCode a.mem)
    (unlock : PushSequence sig [signature, key])
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (flags : readLE s.mem (window 0 + 0) 4 = bits) (clear : bits &&& 1048576 = 0)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0) :
    ∃ t, LegacyReady s t :=
  pops.selectSignatureWith code (unlock.bounds signature (by simp)) program flags clear taproot

/-- The clear-flags second pop enters the legacy branch on a nonempty signature. -/
theorem CheckSigPopped.select (pops : CheckSigPopped sig signature key a s)
    (call : CheckSigCall m i sig h signature key z a) (code : CheckSigCode a.mem)
    (unlock : PushSequence sig [signature, key]) :
    ∃ t, LegacyReady s t :=
  CheckSigPopped.selectWith pops code unlock (pops.legacy call).1
    (pops.legacy call).2.1 rfl (pops.legacy call).2.2

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
