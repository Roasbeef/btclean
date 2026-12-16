import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDriverLast

/-!
  # The x86-64 driver returns the complete hash

  Checked claims:
  * Both transfers and the real return preserve the actual result buffer and signing caller.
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

/-- The driver restored the signing routine and published exactly
the two measured sets of stack stores. -/
structure DriverReturned (v t : State) : Prop where
  /-- The original call link is consumed. -/
  pc : t.pc = btcdAMD64CalcSignatureHashBase + 668
  /-- The caller sees its stack pointer, frame pointer and goroutine. -/
  caller : t.regs 4 = signingSP + 8 ∧ t.regs 5 = signingSP + 240 ∧
    t.regs 14 = 0x6000 ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The original segment base survives. -/
  fs : t.fsBase = v.fsBase
  /-- Only the two destination ranges changed. -/
  mem : t.mem = delivered v.mem
  /-- The initial allocation still supplies the destination pointer. -/
  result : readLE t.mem (signingSP + 232) 8 = singlePtr

/-- The caller reads all 32 original service bytes at its actual RSP. -/
theorem DriverReturned.digest (state : DriverReturned v t) :
    ShaReply.argument t.mem (t.regs 4) 32 = ShaReply.argument v.mem (driverSP + 8) 32 := by
  rw [state.caller.1, state.mem, delivered_argument]

/-- The two transfers leave the real saved link and frame pointer
intact for the checked return into the signing routine. -/
theorem SecondGrant.restore (grant : SecondGrant p scratch prior u v)
    (prev : permissions.Within p) :
    ∃ y t, CheckedTrace p v y ∧ Returns p y (· = t) ∧ DriverReturned v t := by
  obtain ⟨y, run, pc, top, gor, seg, lo, hi, mem⟩ := grant.transfer prev
  have held := grant.held
  have kept : Core.Heap.Preserved live old 296 v.mem y.mem := mem.symm ▸ delivered_kept v.mem
  have img := held.code.after kept
  have link : readLE y.mem (driverSP + 112) 8 = btcdAMD64CalcSignatureHashBase + 668 := by
    rw [mem, delivered_read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact held.link
  obtain ⟨last, t, path, fetch, step, pos, sp, bp, thread, fs, l, h, eq⟩ :=
    wireDriverExit (p := p) (sp := driverSP) (r := y.regs) (f := y.flags) (fs := y.fsBase)
      img.1 (img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩) (cloneRead prev (by decide)) top link
  rw [← pc] at path
  rw [mem, delivered_read (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), held.base] at bp
  refine ⟨y, t, run, ⟨last, t, path, fetch, step, rfl⟩, pos,
    ⟨sp, bp, thread.trans gor, l.trans lo, h.trans hi⟩, fs.trans seg, eq.trans mem, ?_⟩
  rw [eq, mem, delivered_read (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), held.result]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
