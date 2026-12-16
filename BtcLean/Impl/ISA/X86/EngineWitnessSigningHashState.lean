import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashAsk

/-!
  # The driver just after the digest allocation

  Checked claims:
  * The checked entry and explicit record response preserve both
    caller links, the closure, the original thread and the code for
    Reset. No method result is supplied by the response.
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

/-- The allocator preserves every complete caller word from the
return address to the end of the driver frame. -/
theorem HashGrant.top (grant : HashGrant scratch k y) (addr : Word)
    (lo : driverSP.toNat ≤ addr.toNat) (hi : addr.toNat + 8 ≤ hashPtr.toNat) :
    readLE y.mem addr 8 = readLE k.mem addr 8 := by
  have below : (0x7000 : Word).toNat + shaScratch driverSP = driverSP.toNat := by decide
  rw [grant.mem, LegacyBuffer.clear_frame _ _ _ _ _
    (separate (by decide) (by omega) (.inr hi)),
    clobber_frame _ _ _ _ _ (separate (by decide) (by omega) (.inl (by omega)))]

/-- The state returned to the linked driver, before its Reset call. -/
structure HashState (x y : State) : Prop where
  /-- Only the lower stack, caller saves and new object can differ. -/
  frame : HashFrame x.mem y.mem 120
  /-- The driver itself and its callback are still loaded. -/
  linked : SigningSerial y.mem
  /-- All digest methods and types are mapped. -/
  methods : DriverImages y.mem
  /-- The stack guard retains its original value. -/
  guard : readLE y.mem (0x6000 + 16) 8 = 0x7000
  /-- The active stack and current frame pointer reflect the nested call. -/
  caller : y.regs 4 = driverSP + 8 ∧ y.regs 5 = driverSP + 104 ∧ y.regs 14 = 0x6000 ∧
    y.fsBase = x.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0
  /-- Both the saved BP and the driver return link are still present. -/
  saved : readLE y.mem (driverSP + 104) 8 = signingSP + 240 ∧
    readLE y.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 668
  /-- The saved argument points to the same callback closure. -/
  arg : readLE y.mem (driverSP + 152) 8 = x.regs 0

/-- The same reached calls and the measured grant supply all
the caller information needed by the linked driver. -/
theorem HashGrant.state (writer : SigningWriter tx i hash sig method w g x)
    (req : HashRequest x k) (grant : HashGrant scratch k y) : HashState x y := by
  have frame := grant.frame req
  have keep := frame.kept (by decide)
  have after : Core.Heap.Preserved live old 296 k.mem y.mem := by
    intro addr n alive gap
    rw [keep _ _ alive gap, req.mem]
    exact (driverStack_frame _ _ _ (outside (by decide) (by decide) alive gap)).symm
  obtain ⟨_, top, bp, thread, fs, lo, hi, _⟩ := grant.caller
  obtain ⟨sp, base, gor, seg, lower, upper⟩ := req.caller
  rw [sp] at top
  refine ⟨frame, SigningSerial.after writer.linked keep, req.methods.after after,
    (after _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans req.guard,
    ⟨top, bp.trans base, thread.trans gor, fs.trans seg, lo.trans lower, hi.trans upper⟩, ?_, ?_⟩
  · obtain ⟨_, saved, ra, _⟩ := driverStack_words x.mem
    have link := writer.capture.2.2.2.1
    rw [writer.call.caller.1] at link
    rw [grant.top _ (by decide) (by decide), grant.top signingSP (by decide) (by decide),
      req.mem, saved, ra]
    exact ⟨rfl, link⟩
  rw [grant.top _ (by decide) (by decide), req.mem, writer.call.arg]
  exact (driverStack_words _).2.2.2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
