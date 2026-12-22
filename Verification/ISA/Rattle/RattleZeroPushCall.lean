import RattleEmptySignature
import RattleKeyEncoding
import BtcLean.Impl.ISA.X86.EngineWitnessZeroTerminal

/-!
  # From a popped zero-length signature to the direct public key CALL

  Checked claims:
  * Both decoders reach the key checker in 21 cycles with the real slice and link.
  * Any initial arithmetic flags produce the same post-TEST state.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (readLE_store64 DisjointRead)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (window separate)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

variable {op : UInt8} {m : Memory} {sig : List UInt8} {key : BtcLean.Script.Token}
  {a s t : State} {flags : BtcLean.Script.Flags}

/-- A popped zero-length signature reaches the direct key encoding check
with the three saved key words after reading the original legacy fields. -/
theorem zero_push_encoding_call
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (code : CheckSigCode a.mem)
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0) :
    Segment permissions { s with flags := .unknown } (fun k t =>
      k = 21 ∧ ZeroEncodingCall sig op key a s t) := by
  obtain ⟨_, _, _, _, _, _, tls, lo, hi, _, _, top, _, g, base, low, high, _, _, _, _, ok, _⟩ :=
    pops.path
  have image := Eval.preserve pops.path.trace code.handler.1 code.handler.2.1
  have saveAt (f : Flags) :=
    save_signature (r := s.regs) (f := f) (fs := s.fsBase) image code.handler.2.1
      (writable (by decide) (by decide)) (readable (by decide)) (by decide) top ok pops.empty.1
  have atPC := pops.pc
  rw [← atPC] at saveAt
  obtain ⟨_, _, _, first, _, _, rfl⟩ := saveAt s.flags
  obtain ⟨user, _, _, start, run, saved, rfl⟩ := saveAt .unknown
  let u := savedSignatureState s.regs s.mem s.fsBase checkFrame (window 0)
  have save : Framed s.mem u.mem (checkFrame + 648) 64 := saveSignature_framed _ _ _ _ _
  obtain ⟨_, _, v, choose, branch, tested, site, st, _, thread, fs, l, b, recv, mem⟩ :=
    select_empty_signature (r := u.regs) (f := u.flags) (fs := u.fsBase)
      (Eval.preserve first image code.handler.2.1) code.handler.2.1 top (vm := window 0)
      rfl (by decide) (readable (by decide))
      ((save _ _ (separate (by decide) (by decide) (by decide))).trans program)
      ((save _ _ (separate (by decide) (by decide) (by decide))).trans wordAt)
      (btcdFlagArgument_legacy flags).2
      ((save _ _ (separate (by decide) (by decide) (by decide))).trans taproot)
      pops.signatureWords.2.1
  have path := first.trans choose
  obtain ⟨_, _, t, call, invoke, called, entry, sp, _, gt, fs₁, l₁, h₁, vm, ptr, len, cap, push⟩ :=
    call_empty_encoding (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve path image code.handler.2.1) code.handler.2.1 (by decide) st
      (readable (by decide)) (writable (by decide) (by decide))
  rw [← site] at call invoke
  rw [mem] at push
  refine ⟨user, _, t, (start.trans choose).trans call,
    Runs.append (Runs.append run branch) invoke, by rw [saved, tested, called],
    path.trans call, entry, ⟨sp, gt.trans (thread.trans g),
    fs₁.trans (fs.trans (base.trans tls)), l₁.trans (l.trans (low.trans lo)),
    h₁.trans (b.trans (high.trans hi))⟩, ?_,
    ⟨vm.trans recv, ?_, ?_, ?_⟩, push⟩
  · rw [push, readLE_store64]
  · rw [ptr, mem]
    simp (disch := decide) only [savedSignatureState, saveSignature,
      DisjointRead.read_field]
    exact pops.keyWords.1
  · rw [len, mem]
    simp (disch := decide) only [savedSignatureState, saveSignature,
      DisjointRead.read_field]
    exact pops.keyWords.2.1
  rw [cap, mem]
  simp (disch := decide) only [savedSignatureState, saveSignature,
      DisjointRead.read_field]
  exact pops.keyWords.2.2

#assert_axioms zero_push_encoding_call

end BtcLean.Impl.ISA.X86.Rattle
