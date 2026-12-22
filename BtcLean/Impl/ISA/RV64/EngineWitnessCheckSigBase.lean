import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigPrepare

/-!
  # The actual RV64 newBaseSigVerifier call

  Checked claims:
  * The checked call reaches the linked constructor at 0x2d4530.
  * Its key and signature slices come from the selected unlocking script.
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

/-- The selected handler reaches the constructor with the popped
key and signature and the engine that supplied them. -/
structure BaseVerifier (sig : List UInt8) (signature key : Script.Token) (a t : State) : Prop where
  /-- The handler crossed both pops, checked the engine and cleared both objects. -/
  path : ∃ s u v, CheckSigPopped sig signature key a s ∧ LegacyReady s u ∧ Prepared u v ∧
    CheckedTrace permissions v t ∧ t.mem = v.mem
  /-- The constructor is at its pinned address. -/
  pc : t.pc = btcdRV64NewBaseSigVerifierBase
  /-- The linked call returns to opcodeCheckSig +1728. -/
  link : t.regs 1 = btcdRV64OpcodeCheckSigBase + 1728
  /-- The caller stack and goroutine remain available. -/
  stack : t.regs 2 = checkSigSP ∧ t.regs 27 = 0x6000
  /-- The engine follows the two three-word slices. -/
  engine : t.regs 16 = window 0
  /-- The first three argument words designate the actual key slice. -/
  publicKey : t.regs 10 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    t.regs 11 = word key.data.length ∧
    t.regs 12 = sliceCapacity signature.byteSize sig.length key.opcode
  /-- The following three words designate the original signature. -/
  signatureWords : t.regs 13 = sliceBase 0xc000 0 sig.length signature.opcode ∧
    t.regs 14 = word signature.data.length ∧
    t.regs 15 = sliceCapacity 0 sig.length signature.opcode

/-- The three saved words for the key survive the stores for
the signature and the two object clears. -/
theorem Prepared.keyWords (init : Prepared u v)
    (ready : LegacyReady s u) (pops : CheckSigPopped sig signature key a s) :
    readLE v.mem (checkSigSP + 424) 8 =
      sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    readLE v.mem (checkSigSP + 368) 8 = word key.data.length ∧
    readLE v.mem (checkSigSP + 400) 8 = sliceCapacity signature.byteSize sig.length key.opcode := by
  obtain ⟨p, n, c, _⟩ := pops.saved
  obtain ⟨_, _, _, _, _, _, _, _, _, _, mem⟩ := ready
  have keep := init.2.2.2
  rw [keep, keep, keep, mem]
  · simp (disch := decide) only [savedSignature, signatureSaved, DisjointRead.read_field, p, n, c,
      and_self]
  all_goals apply separate <;> decide

/-- The actual reloads and direct call reach the pinned constructor.
Neither input has been parsed or checked for cryptographic validity. -/
theorem CheckSigPopped.invokeReady (pops : CheckSigPopped sig signature key a s)
    (code : CheckSigCode a.mem)
    (ready : LegacyReady s u)
    (program : readLE s.mem (window 0 + 392) 8 = 0) :
    ∃ t, BaseVerifier sig signature key a t := by
  have beginAt : CheckedTrace permissions a u := pops.trace.trans ready.1
  have ex := code.handler.2.1
  obtain ⟨v, init⟩ := ready.prepare program
    (beginAt.mapped code.handler.1 ex.2) ex
  obtain ⟨_, _, top, g, engine, data, len, space, _⟩ := id ready
  obtain ⟨rs, rg, vm, d, l, c⟩ := init.2.2.1
  have steps : CheckedTrace permissions a v := beginAt.trans init.1
  obtain ⟨t, path, pc, ra, stack, thread, arg, x, y, z, sigData, sigLen, sigCap, mem⟩ :=
    callBaseVerifier (r := v.regs) (steps.mapped code.handler.1 ex.2) ex
      (rs.trans top) (readable (by decide)) (by decide)
  rw [← init.2.1] at path
  obtain ⟨ptr, size, cap⟩ := init.keyWords ready pops
  obtain ⟨_, _, _, _, base, n, k, _⟩ := pops.result
  exact ⟨t, ⟨s, u, v, pops, ready, init, path, mem⟩, pc, ra,
    ⟨stack, thread.trans (rg.trans g)⟩, arg.trans (vm.trans engine),
    ⟨x.trans ptr, y.trans size, z.trans cap⟩,
    sigData.trans (d.trans (data.trans base)), sigLen.trans (l.trans (len.trans n)),
    sigCap.trans (c.trans (space.trans k))⟩

/-- The clear-flags caller invokes the constructor on both original slices. -/
theorem CheckSigPopped.invoke (pops : CheckSigPopped sig signature key a s)
    (call : CheckSigCall m i sig h signature key z a) (code : CheckSigCode a.mem)
    (unlock : PushSequence sig [signature, key]) :
    ∃ t, BaseVerifier sig signature key a t := by
  obtain ⟨_, ready⟩ := pops.select call code unlock
  exact pops.invokeReady code ready (pops.legacy call).1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
