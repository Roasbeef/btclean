import BtcLean.Impl.ISA.X86.EngineWitnessFlagVerifier
import BtcLean.Impl.ISA.X86.EngineWitnessSigOrigin
import BtcLean.Impl.ISA.X86.ExecuteEmptySignature
import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # The x86-64 public-key check after a zero-length push

  Both stack removals have returned. The zero signature length selects
  the direct encoding check, which reloads the original key. The key
  starts after the entire preceding token, including its length field.

  Checked claims:
  * The key encoding check receives the engine and the key at its actual offset.
  * The actual handler link is in place before the check.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {op : UInt8} {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- The zero-length branch calls the key checker with the caller's
actual engine, complete key slice and return address. -/
structure ZeroEncodingCall (sig : List UInt8) (op : UInt8) (key : Script.Token)
    (a s t : State) : Prop where
  /-- The path starts at the second linked pop's return. -/
  path : CheckedTrace permissions s t
  /-- The measured target is the key encoding check. -/
  pc : t.pc = btcdAMD64CheckPubKeyEncodingBase
  /-- The frame, thread and Go ABI registers come from the handler. -/
  frame : t.regs 4 = checkFrame + 288 ∧ t.regs 14 = 0x6000 ∧
    t.fsBase = a.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The real link selects the test for a nil result. -/
  link : readLE t.mem (checkFrame + 288) 8 = btcdAMD64OpcodeCheckSigBase + 2775
  /-- The VM and the three key words are the original arguments. -/
  args : t.regs 0 = window 0 ∧
    t.regs 3 = sliceBase 0xc000 (Script.Token.mk op []).byteSize sig.length key.opcode ∧
    t.regs 1 = word key.data.length ∧
    t.regs 7 = sliceCapacity (Script.Token.mk op []).byteSize sig.length key.opcode
  /-- Only the link and signature header were spilled. -/
  memory : t.mem = storeLE 8 (saveSignature s.mem checkFrame (s.regs 0) (s.regs 3) (s.regs 1))
    (checkFrame + 288) (btcdAMD64OpcodeCheckSigBase + 2775)

/-- A popped empty signature reaches the direct key encoding check
with the three saved key words after reading the original legacy fields. -/
theorem CheckSigPopped.callZero
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (code : CheckSigCode a.mem)
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags)
    (taproot : readLE s.mem (window 0 + 424) 8 = 0) :
    ∃ t, ZeroEncodingCall sig op key a s t := by
  obtain ⟨_, _, _, _, _, _, tls, lo, hi, _, _, top, _, g, base, low, high, _, _, _, _, ok, _⟩ :=
    pops.path
  have image := Eval.preserve pops.path.trace code.handler.1 code.handler.2.1
  obtain ⟨_, u, first, before, rsp, _, thr, seg, left, right, arg, _, y, _, heap⟩ :=
    saveCheckSig (r := s.regs) (f := s.flags) (fs := s.fsBase) image code.handler.2.1
      (writable (by decide) (by decide)) (readable (by decide)) top ok pops.empty.1
  rw [← pops.pc] at first
  have save : Framed s.mem u.mem (checkFrame + 648) 64 :=
    heap ▸ saveSignature_framed _ _ _ _ _
  obtain ⟨_, v, choose, site, st, _, thread, fs, l, b, recv, mem⟩ :=
    selectEmptySignature (r := u.regs) (f := u.flags) (fs := u.fsBase)
      (Eval.preserve first image code.handler.2.1) code.handler.2.1 rsp arg (readable (by decide))
      ((save _ _ (separate (by decide) (by decide) (by decide))).trans program)
      ((save _ _ (separate (by decide) (by decide) (by decide))).trans wordAt)
      (btcdFlagArgument_legacy flags).2
      ((save _ _ (separate (by decide) (by decide) (by decide))).trans taproot)
      (y.trans pops.signatureWords.2.1)
  rw [← before] at choose
  have path := first.trans choose
  obtain ⟨_, t, call, entry, sp, _, gt, fs₁, l₁, h₁, vm, ptr, len, cap, push⟩ :=
    callEmptyEncoding (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve path image code.handler.2.1) code.handler.2.1 st
      (readable (by decide)) (writable (by decide) (by decide))
  rw [← site] at call
  rw [mem, heap] at push
  refine ⟨t, path.trans call, entry, ⟨sp, gt.trans (thread.trans (thr.trans g)),
    fs₁.trans (fs.trans (seg.trans (base.trans tls))),
    l₁.trans (l.trans (left.trans (low.trans lo))),
    h₁.trans (b.trans (right.trans (high.trans hi)))⟩, ?_,
    ⟨vm.trans recv, ?_, ?_, ?_⟩, push⟩
  · rw [push, readLE_store64]
  · rw [ptr, mem, heap]
    simp (disch := decide) only [saveSignature, DisjointRead.read_field]
    exact pops.keyWords.1
  · rw [len, mem, heap]
    simp (disch := decide) only [saveSignature, DisjointRead.read_field]
    exact pops.keyWords.2.1
  rw [cap, mem, heap]
  simp (disch := decide) only [saveSignature, DisjointRead.read_field]
  exact pops.keyWords.2.2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
