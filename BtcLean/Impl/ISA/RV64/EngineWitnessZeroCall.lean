import BtcLean.Impl.ISA.RV64.EngineWitnessFlagVerifier
import BtcLean.Impl.ISA.RV64.EngineWitnessSigOrigin
import BtcLean.Impl.ISA.RV64.ExecuteEmptySignature
import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # The RV64 public-key check after a zero-length push

  Both stack removals have returned. The zero signature length selects
  the direct encoding check, which reloads the original key. The key
  starts after the entire preceding token, including its length field.

  Checked claims:
  * The key encoding check receives the engine and the key at its actual offset.
  * The actual handler link is in place before the check.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {op : UInt8} {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- The zero-length branch calls the key checker with the caller's
actual engine, complete key slice and return address. -/
structure ZeroEncodingCall (sig : List UInt8) (op : UInt8) (key : Script.Token)
    (s t : State) : Prop where
  /-- The path starts at the second linked pop's return. -/
  path : CheckedTrace permissions s t
  /-- The measured target is the key encoding check. -/
  pc : t.pc = btcdRV64CheckPubKeyEncodingBase
  /-- The frame and thread registers are those of the reached handler. -/
  frame : t.regs 2 = checkSigSP ∧ t.regs 27 = 0x6000
  /-- The real link selects the test for a nil result. -/
  link : t.regs 1 = btcdRV64OpcodeCheckSigBase + 2380
  /-- The VM and the three key words are the original arguments. -/
  args : t.regs 10 = window 0 ∧
    t.regs 11 = sliceBase 0xc000 (Script.Token.mk op []).byteSize sig.length key.opcode ∧
    t.regs 12 = word key.data.length ∧
    t.regs 13 = sliceCapacity (Script.Token.mk op []).byteSize sig.length key.opcode
  /-- Only the signature header was spilled. -/
  memory : t.mem = savedSignature s

/-- A popped empty signature reaches the direct key encoding check
with the three saved key words after reading the original legacy fields. -/
theorem CheckSigPopped.callZero
    (pops : CheckSigPopped sig ⟨op, []⟩ key a s)
    (code : CheckSigCode a.mem)
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0) :
    ∃ t, ZeroEncodingCall sig op key s t := by
  obtain ⟨pc, top, g, _, _, len, _, nil, _⟩ := pops.result
  have prog := code.handler
  obtain ⟨u, run, next, sp, thread, engine, _, size, _, heap⟩ :=
    saveSignature (r := s.regs) (sp := checkSigSP) (vm := window 0)
      (pops.trace.mapped prog.1 prog.2.1.2) prog.2.1
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
      top nil ⟨by decide, readable (by decide)⟩ pops.saved.2.2.2.1
  rw [← pc] at run
  have keep : Framed s.mem u.mem (checkSigSP + 360) 64 :=
    heap ▸ signatureSaved_framed _ _ _ _ _
  obtain ⟨v, choose, after, st, tg, vm, more⟩ :=
    selectEmptySignature (w := false) (r := u.regs)
      (CheckedTrace.mapped (pops.trace.trans run) prog.1 prog.2.1.2)
      prog.2.1 engine (readable (by decide)) (by decide)
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans program)
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans wordAt)
      (btcdFlagArgument_legacy flags).1
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans taproot) (size.trans len)
  rw [← next] at choose
  have path := run.trans choose
  obtain ⟨t, call, site, stack, goroutine, link, receiver, ptr, length, cap, mem⟩ :=
    callEmptyEncoding (r := v.regs)
      (CheckedTrace.mapped (pops.trace.trans path) prog.1 prog.2.1.2)
      prog.2.1 (st.trans sp) (readable (by decide)) (by decide)
  rw [← after] at call
  rw [heap] at more
  refine ⟨t, path.trans call, site, ⟨stack, goroutine.trans (tg.trans (thread.trans g))⟩,
    link, ⟨receiver.trans vm, ?_, ?_, ?_⟩, mem.trans more⟩
  · rw [ptr, more]
    simp (disch := decide) only [signatureSaved, DisjointRead.read_field]
    exact pops.saved.1
  · rw [length, more]
    simp (disch := decide) only [signatureSaved, DisjointRead.read_field]
    exact pops.saved.2.1
  rw [cap, more]
  simp (disch := decide) only [signatureSaved, DisjointRead.read_field]
  exact pops.saved.2.2.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
