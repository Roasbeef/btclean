import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondCode
import BtcLean.Impl.ISA.X86.ExecuteWireDigestReturn

/-!
  # The x86-64 first digest transfer

  Checked claims:
  * The checked driver moves the measured digest into its own temporary.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- Four copied words contain exactly the 32 submitted source bytes. -/
theorem driverCopyArgument (m : Memory) (src dst : Word) :
    ShaReply.argument (copyFields m src dst 4) dst 32 = ShaReply.argument m src 32 := by
  rw [ShaReply.argument, ShaReply.argument]
  apply congrArg List.ofFn
  funext j
  exact congrArg UInt8.ofBitVec (cloneByte (n := 4) (by decide) j.isLt)

/-- The checked stack address pair and both vector moves place the SHA
result in the temporary while retaining the actual stack and thread. -/
theorem SecondGrant.temporary (grant : SecondGrant p scratch prior u v)
    (prev : permissions.Within p) :
    ∃ t, CheckedTrace p v t ∧ t.pc = btcdAMD64DoubleHashRawBase + 213 ∧
      t.regs 4 = driverSP + 8 ∧ t.regs 14 = 0x6000 ∧ t.fsBase = v.fsBase ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 1 = driverSP + 64 ∧
      t.mem = copyFields v.mem (driverSP + 8) (driverSP + 64) 4 := by
  obtain ⟨top, _, gor, lo, hi⟩ := grant.caller
  have img := grant.held.code
  have ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size :=
    img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩
  obtain ⟨_, a, run, pc, sp, _, thread, fs, low, high, src, dst, mem⟩ :=
    wireDriverFirst (p := p) (r := v.regs) (f := v.flags) (fs := v.fsBase) img.1 ex
  rw [← grant.pc] at run
  rw [top] at src dst
  obtain ⟨_, t, copy, pos, base, _, g', seg, l, h, _, address, eq⟩ :=
    wireDigestFirst (p := p) (src := driverSP + 8) (dst := driverSP + 64)
      (r := a.regs) (f := a.flags) (fs := a.fsBase) (mem.symm ▸ img.1) ex
      (separate (by decide) (by decide) (by decide)) (cloneRead prev (by decide))
      (wireWritable prev (by decide) (by decide)) src dst
  rw [← pc] at copy
  exact ⟨t, run.trans copy, pos, base.trans (sp.trans top), g'.trans (thread.trans gor),
    seg.trans fs, l.trans (low.trans lo), h.trans (high.trans hi), address, mem ▸ eq⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
