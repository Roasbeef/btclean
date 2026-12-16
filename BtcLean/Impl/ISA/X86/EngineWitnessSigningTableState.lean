import BtcLean.Impl.ISA.X86.EngineWitnessSigningTableGrant

/-!
  # The ready driver after type assertion

  Checked claims:
  * The original SHA-256 state, closure, caller and descriptors
    survive the response alongside the new dynamic table.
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

/-- The live driver can now reload both arguments of the callback. -/
structure TableState (x e : State) : Prop where
  /-- The driver's changes fit below the signing body and in a
  single bounded heap range covering the digest and method table. -/
  frame : HashFrame x.mem e.mem 160
  /-- The actual digest and linked code remain available. -/
  initial : HashInitial e.mem hashPtr
  /-- The old driver and callback are loaded. -/
  linked : SigningSerial e.mem
  /-- The startup cache and all linked methods remain in memory. -/
  methods : DriverImages e.mem
  /-- The stack guard is unchanged. -/
  guard : readLE e.mem (0x6000 + 16) 8 = 0x7000
  /-- The driver frame and goroutine are the originals. -/
  caller : e.regs 4 = driverSP + 8 ∧ e.regs 5 = driverSP + 104 ∧ e.regs 14 = 0x6000 ∧
    e.fsBase = x.fsBase ∧ e.regs 46 = 0 ∧ e.regs 47 = 0
  /-- Both the driver's saved BP and its signing continuation survive. -/
  saved : readLE e.mem (driverSP + 104) 8 = signingSP + 240 ∧
    readLE e.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 668
  /-- The saved closure and digest are the received pointers. -/
  args : readLE e.mem (driverSP + 152) 8 = x.regs 0 ∧ readLE e.mem (driverSP + 96) 8 = hashPtr

/-- The type assertion and reply preserve the caller, digest and
callback even when the entire private stack is overwritten. -/
theorem WriterGrant.state (result : ResetReturn y z) (state : HashState x z)
    (ptr : readLE z.mem (driverSP + 96) 8 = hashPtr)
    (req : WriterRequest z d) (grant : WriterGrant scratch d e) : TableState x e := by
  have after : WriterFrame z.mem e.mem := by rw [grant.mem]; exact req.combined _
  have keep := after.widen.kept (by decide)
  obtain ⟨sp, bp, g, tls, lo, hi⟩ := grant.caller
  obtain ⟨top, base, thread, fs, l, h⟩ := req.caller
  rw [top] at sp
  refine ⟨state.frame.table after, after.digest result.initial,
    SigningSerial.after state.linked keep,
    state.methods.after keep, (keep _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans state.guard,
    ⟨sp, bp.trans base, g.trans thread, tls.trans (fs.trans state.caller.2.2.2.1),
      lo.trans l, hi.trans h⟩, ?_, ?_⟩
  · exact ⟨(after.read (by decide) (by decide)).trans state.saved.1,
      (after.read (by decide) (by decide)).trans state.saved.2⟩
  exact ⟨(after.read (by decide) (by decide)).trans state.arg,
    (after.read (by decide) (by decide)).trans ptr⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
