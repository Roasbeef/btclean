import BtcLean.Impl.ISA.RV64.ExecuteCheckSigClear
import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker

/-!
  # The signature and engine at RV64 opcodeCheckSig +108

  Checked claims:
  * The flag test on this path depends only on bit 20.
  * The three saved words are precisely the signature slice.
  * The handler retrieves its original engine pointer.
  * Plain execution with a nonempty signature reaches the first clear loop.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}

/-- The returned signature is saved next to the key header in the handler frame. -/
def signatureSaved (m : Memory) (sp ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 376) cap) (sp + 416) ptr) (sp + 360) len

/-- The writes stay inside the 64-byte area containing the three signature words. -/
theorem signatureSaved_framed (m : Memory) (sp ptr len cap : Word) :
    Framed m (signatureSaved m sp ptr len cap) (sp + 360) 64 := by
  unfold signatureSaved
  intro a n away
  rw [DisjointRead.read_store, DisjointRead.read_store, DisjointRead.read_store]
  · simpa [BitVec.add_assoc] using away.storeField 16 8 (by decide)
  · simpa [BitVec.add_assoc] using away.storeField 56 8 (by decide)
  · simpa using away.storeField 0 8 (by decide)

/-- A nil error from the second pop leads to three checked stores
and reloads the engine from the caller's argument area. -/
theorem saveSignature (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead sp 1056 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (write : Span p.writable sp 1056) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (nil : r 13 = 0)
    (access : DataAccess p.readable (sp + 1096) 8) (saved : readLE m (sp + 1096) 8 = vm) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 94, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 108 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 16 = vm ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = signatureSaved m sp (r 10) (r 11) (r 12)) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have capacity := mapped.afterStore 8 (r 12) (safe.storeField 376 8 (by decide))
  rv_block capacity
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have data := capacity.afterStore 8 (r 10) (safe.storeField 416 8 (by decide))
  rv_block data
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have length := data.afterStore 8 (r 11) (safe.storeField 360 8 (by decide))
  rv_block length 108
  rw [stack]
  refine ⟨access, _, .refl, rfl, stack, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp (disch := decide) only [DisjointRead.read_field, saved]
  rfl

/-- A legacy script with bit 20 clear and a version-zero program both
reach the first clear loop with a nonempty signature. -/
theorem selectVerifier {w : Bool} {bits : Word}
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (engine : r 16 = vm) (access : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (program : Route w vm m) (flags : readLE m (vm + 0) 4 = bits)
    (clear : bits &&& 1048576 = 0)
    (taproot : readLE m (vm + 424) 8 = 0) (nonempty : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 108, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 330 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 16 = vm ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 5 = r 2 + 432 ∧ t.regs 6 = r 2 + 688 ∧ t.mem = m) := by
  have last (q : Nat → Word) (keep : SignatureRegs r q) :
      CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 310, q, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 330 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 16 = vm ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 5 = r 2 + 432 ∧ t.regs 6 = r 2 + 688 ∧ t.mem = m) := by
    obtain ⟨k2, k27, k16, k10, k11, k12⟩ := keep
    have engine_ := k16.trans engine
    rv_block mapped
    rw [engine_]
    refine ⟨Spend.rvSlot access align (by decide) (by decide) (by decide), ?_⟩
    rw [taproot, ite_eq_right (by decide)]
    rv_block mapped
    rw [ite_eq_right (by rw [beq_iff_eq]; exact k11 ▸ nonempty)]
    rv_block mapped 330
    exact ⟨_, .refl, rfl, k2, k27, engine_, k10, k11, k12,
      congrArg (· + 432) k2, congrArg (· + 688) k2, rfl⟩
  rv_block mapped
  rw [engine]
  refine ⟨Spend.rvSlot access align (by decide) (by decide) (by decide), ?_⟩
  cases w with
  | true =>
    rw [ite_eq_left (by rw [bne_iff_ne]; exact program.1)]
    exact last _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    rw [show readLE m (vm + 392) 8 = 0 from program, ite_eq_right (by decide)]
    rv_block mapped
    rw [engine]
    refine ⟨?_, ?_⟩
    · simpa using Spend.rvSlot (off := 0) (n := 4) access align (by decide) (by decide)
        (by decide)
    have flags : readLE m vm 4 = bits := by simpa using flags
    rw [flags, ite_eq_left (by rw [beq_iff_eq]; exact clear)]
    exact last _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The clear-flags caller enters the legacy branch for a nonempty signature. -/
theorem selectLegacy (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (engine : r 16 = vm) (access : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (program : readLE m (vm + 392) 8 = 0) (flags : readLE m (vm + 0) 4 = 0)
    (taproot : readLE m (vm + 424) 8 = 0) (nonempty : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 108, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 330 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 16 = vm ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 5 = r 2 + 432 ∧ t.regs 6 = r 2 + 688 ∧ t.mem = m) :=
  selectVerifier (w := false) mapped ex engine access align program flags rfl taproot nonempty

end BtcLean.Impl.ISA.RV64.Execute
