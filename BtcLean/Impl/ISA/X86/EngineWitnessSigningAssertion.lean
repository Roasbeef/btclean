import BtcLean.Impl.ISA.X86.EngineWitnessSigningLookup

/-!
  # The reached runtime type assertion

  Checked claims:
  * The driver supplies exactly the installed writer assertion and
    digest pointer type, and pushes the real +140 continuation.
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

/-- The checked driver reaches the runtime with its actual arguments. -/
structure WriterRequest (z d : State) : Prop where
  /-- This call follows a miss on the same observed cache. -/
  miss : ∃ a, WriterMiss z a ∧ CheckedTrace (hashAccess permissions) a d
  /-- The target is the runtime type assertion. -/
  pc : d.pc = btcdAMD64TypeAssertBase
  /-- Both input registers name the linked descriptors. -/
  args : d.regs 0 = btcdAMD64WriterAssertBase ∧ d.regs 3 = btcdAMD64ShaDigestPointerTypeBase
  /-- The actual caller stack and thread are active. -/
  caller : d.regs 4 = driverSP ∧ d.regs 5 = driverSP + 104 ∧ d.regs 14 = 0x6000 ∧
    d.fsBase = z.fsBase ∧ d.regs 46 = 0 ∧ d.regs 47 = 0
  /-- Only the CALL link is written on the miss path. -/
  mem : d.mem = storeLE 8 z.mem driverSP (btcdAMD64DoubleHashRawBase + 140)
  /-- The executable target, descriptors and startup cache remain. -/
  methods : DriverImages d.mem
  /-- The original no-growth guard survives this call. -/
  guard : readLE d.mem (0x6000 + 16) 8 = 0x7000

/-- The linked call follows the actual nil-slot test, preserving the
input descriptor, cache and surviving thread guard at its target. -/
theorem ResetReturn.assertion (result : ResetReturn y z) (state : HashState x z) :
    ∃ d, WriterRequest z d := by
  obtain ⟨a, miss⟩ := result.lookup state
  have img := SigningSerial.driver state.linked
  obtain ⟨top, base, g, tls, lo, hi⟩ := miss.caller
  obtain ⟨_, d, path, pc, sp, bp, gor, fs, l, h, ax, bx, mem⟩ :=
    driverAssert (f := a.flags) (fs := a.fsBase) (m := a.mem)
      (by rw [miss.mem]; exact img.1) img.2.1 (writable (by decide) (by decide)) miss.slot top
  rw [← miss.pc] at path
  rw [miss.mem] at mem
  have keep : Core.Heap.Preserved live old 296 z.mem d.mem := by
    intro addr n alive away
    rw [mem]
    exact DisjointRead.read_store (outside (by decide) (by decide) alive away) _ _
  refine ⟨d, ⟨a, miss, hashAccess_trace path⟩, pc, ⟨ax, bx.trans miss.typ⟩,
    ⟨sp, bp.trans base, gor.trans g, fs.trans tls, l.trans lo, h.trans hi⟩, mem,
    state.methods.after keep, ?_⟩
  rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)), state.guard]

/-- The miss and call are one checked trace from the Reset return. -/
theorem WriterRequest.trace (req : WriterRequest z d) :
    CheckedTrace (hashAccess permissions) z d := by
  obtain ⟨_, miss, call⟩ := req.miss
  obtain ⟨_, first, _, _, _, _, _, probe⟩ := miss.lookup
  exact (first.trans probe).trans call

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
