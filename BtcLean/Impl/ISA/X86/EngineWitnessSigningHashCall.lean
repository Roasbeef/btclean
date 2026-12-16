import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashStack

/-!
  # The reached digest allocation request

  Checked claims:
  * The checked prologue consumes the same closure, registers and
    thread guard that entered DoubleHashRaw. Both links, the exact
    allocation type and live code survive at the nested call.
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

/-- The digest allocator is reached on the actual hash-driver path. -/
structure HashRequest (x k : State) : Prop where
  /-- The checked trace uses the executable view for all hash code. -/
  trace : CheckedTrace (hashAccess permissions) x k
  /-- The target is the linked Go allocator. -/
  pc : k.pc = btcdAMD64NewObjectBase
  /-- The old BP and the actual RSP reflect the driver prologue. -/
  caller : k.regs 4 = driverSP ∧ k.regs 5 = driverSP + 104 ∧ k.regs 14 = 0x6000 ∧
    k.fsBase = x.fsBase ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The argument names the digest record type. -/
  typ : k.regs 0 = btcdAMD64ShaDigestTypeBase
  /-- The checked saves, clears and CALL give the entire stack update. -/
  mem : k.mem = driverStack x.mem
  /-- The linked allocator remains available. -/
  alloc : SigningImages k.mem
  /-- The digest record, interface and assertion are available together. -/
  methods : DriverImages k.mem
  /-- The current stack guard survives every store. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000

/-- The actual argument and both saved links reach the allocator
with the same original mappings and thread guard. -/
theorem SigningWriter.request (writer : SigningWriter tx i hash sig method w g x)
    (images : SigningImages x.mem) (methods : DriverImages x.mem) :
    ∃ k, HashRequest x k := by
  have img := SigningSerial.driver writer.linked
  obtain ⟨sp, bp, thread, _, lo, hi⟩ := writer.call.caller
  have guard : UserSpan permissions.readable (x.regs 14 + 16) 8 := by
    rw [thread]
    exact readable (by decide)
  have room : (readLE x.mem (x.regs 14 + 16) 8).toNat < (driverSP + 112).toNat := by
    rw [thread, writer.guard]
    decide
  have access : UserSpan permissions.writable driverSP 160 := writable (by decide) (by decide)
  obtain ⟨_, d, first, pc, top, link, gor, fs, l, h, mem⟩ :=
    startHash (f := x.flags) (fs := x.fsBase) img.1 img.2.1 access guard room sp
  rw [← writer.call.pc] at first
  rw [bp, writer.call.arg] at mem
  have safe := missesText access img.2.1
  have lower := img.1.afterStore 8 (signingSP + 240) (safe.storeField 104 8 (by decide))
  have loaded := lower.afterStore 8 (signingSP + 208) (safe.storeField 152 8 (by decide))
  have kept : Btcd.RiscV.Text.Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw d.mem := by
    rw [mem]
    exact loaded
  obtain ⟨_, k, second, target, stack, base, p, seg, low, high, typ, out⟩ :=
    startHashBuffer (f := d.flags) (fs := d.fsBase) kept img.2.1 access top (l.trans lo)
      (h.trans hi)
  rw [← pc] at second
  rw [mem] at out
  have keep : Core.Heap.Preserved live old 296 x.mem k.mem := by
    intro addr n alive gap
    rw [out]
    exact driverStack_frame _ _ _ (outside (by decide) (by decide) alive gap)
  refine ⟨k, hashAccess_trace (first.trans second), target,
    ⟨stack, base.trans link, p.trans (gor.trans thread), seg.trans fs,
      low.trans (l.trans lo), high.trans (h.trans hi)⟩, typ, out,
    images.after keep, methods.after keep, ?_⟩
  exact (keep _ _ (RV64.EngineWitness.low (by decide))
    (separate (by decide) (by decide) (by decide))).trans writer.guard

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
