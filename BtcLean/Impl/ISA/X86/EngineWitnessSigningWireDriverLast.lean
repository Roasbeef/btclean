import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDriverFirst

/-!
  # The x86-64 caller result slot

  Checked claims:
  * The caller receives both halves of the actual SHA digest in its stack area.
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

/-- The two measured destination ranges are the driver's temporary
and the 32-byte result at the start of its caller's argument area. -/
def delivered (m : Memory) : Memory :=
  copyFields (copyFields m (driverSP + 8) (driverSP + 64) 4)
    (driverSP + 64) (signingSP + 8) 4

/-- The caller sees the complete original digest after both transfers. -/
theorem delivered_argument (m : Memory) :
    ShaReply.argument (delivered m) (signingSP + 8) 32 =
      ShaReply.argument m (driverSP + 8) 32 := by
  rw [delivered, driverCopyArgument, driverCopyArgument]

/-- The two copies preserve each read outside their actual destinations. -/
theorem delivered_read {a : Word} {k : Nat}
    (temp : DisjointRead (driverSP + 64) 32 a k)
    (result : DisjointRead (signingSP + 8) 32 a k) :
    readLE (delivered m) a k = readLE m a k :=
  (copyFields_span _ _ _ 4 4 (by decide) (by decide) _ _ result).trans
    (copyFields_span _ _ _ 4 4 (by decide) (by decide) _ _ temp)

/-- The two copies retain all installed code and data. -/
theorem delivered_kept (m : Memory) :
    Core.Heap.Preserved live old 296 m (delivered m) :=
  fun _ _ seen safe => delivered_read (outside (by decide) (by decide) seen safe)
    (outside (by decide) (by decide) seen safe)

/-- The second pair of moves reads the first destination through CX,
then writes into the caller's result slot. -/
theorem SecondGrant.transfer (grant : SecondGrant p scratch prior u v)
    (prev : permissions.Within p) :
    ∃ y, CheckedTrace p v y ∧ y.pc = btcdAMD64DoubleHashRawBase + 236 ∧
      y.regs 4 = driverSP + 8 ∧ y.regs 14 = 0x6000 ∧ y.fsBase = v.fsBase ∧
      y.regs 46 = 0 ∧ y.regs 47 = 0 ∧ y.mem = delivered v.mem := by
  obtain ⟨t, first, atT, top, gor, segT, lo, hi, cx, temp⟩ := grant.temporary prev
  have frame : Framed v.mem t.mem (driverSP + 64) 32 := by
    rw [temp]; exact copyFields_span _ _ _ 4 4 (by decide) (by decide)
  have kept : Core.Heap.Preserved live old 296 v.mem t.mem :=
    fun _ _ seen safe => frame _ _ (outside (by decide) (by decide) seen safe)
  have img := grant.held.code.after kept
  have ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size :=
    img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩
  obtain ⟨_, a, run, pc, sp, _, thread, fs, low, high, src, dst, mem⟩ :=
    wireDriverLast (p := p) (r := t.regs) (f := t.flags) (fs := t.fsBase) img.1 ex
  rw [← atT] at run
  rw [top] at dst
  obtain ⟨_, y, copy, pos, base, _, g', seg, l, h, _, _, eq⟩ :=
    wireDigestLast (p := p) (src := driverSP + 64) (dst := signingSP + 8)
      (r := a.regs) (f := a.flags) (fs := a.fsBase) (mem.symm ▸ img.1) ex
      (separate (by decide) (by decide) (by decide)) (cloneRead prev (by decide))
      (wireWritable prev (by decide) (by decide)) (src.trans cx) dst
  rw [← pc] at copy
  rw [mem, temp] at eq
  exact ⟨y, first.trans (run.trans copy), pos, base.trans (sp.trans top),
    g'.trans (thread.trans gor), seg.trans (fs.trans segT),
    l.trans (low.trans lo), h.trans (high.trans hi), eq⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
