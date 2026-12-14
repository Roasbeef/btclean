import BtcLean.Impl.ISA.X86.VerifySplitUnlock

/-!
  # The live stack between two x86-64 interpreter calls

  The first interpreter writes the main vector at offset 1,984.
  It leaves the backup header, saved inputs, witness pointer and
  register saves in the verifier frame intact.

  Checked claims:
  * The checked first return supplies the argument slots for the
    next call, a one-item main header and an empty backup.
  * Caller writes inside the frame preserve both heap objects.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

/-- The locking interpreter receives the top item from scriptSig
with the original caller frame, empty backup and clear P2SH bit. -/
structure SplitCall (p : Permissions) (live : Word → Prop) (base sp low fs canary : Word)
    (r : Nat → Word) (m : Memory) (fresh ptr : Word) (bytes : List UInt8) (u : State) : Prop where
  /-- The locking call passes the main stack and the scriptPubKey object. -/
  call : EvalCall base sp fs r 523 (r 6) 2304 u
  /-- The verifier saves and guard survive. -/
  saved : Saved u.mem sp canary r
  /-- The caller inputs remain in their slots. -/
  inputs : Inputs u.mem sp r
  /-- The selected witness pointer survives. -/
  selected : readLE u.mem (sp + 1952#64) 8 = witness base (r 2)
  /-- The saved P2SH bit is clear. -/
  bit : (readLE u.mem (sp + 1896#64) 4).truncate 32 = 0
  /-- The stack pointer slot still selects the main header. -/
  main : readLE u.mem (sp + 1920#64) 8 = sp + 1984#64
  /-- The backup vector remains unallocated. -/
  backup : Output.Header u.mem (sp + 2016) 0 0 0
  /-- The single occupied slot also exhausts the array capacity. -/
  header : Output.Header u.mem (sp + 1984) fresh (fresh + 24) (fresh + 24)
  /-- The stack allocation remains live. -/
  array : StackMove.Allocation live p fresh
  /-- The payload occupies its own storage away from the header. -/
  storage : StackCopy.DataAllocation (StackCopy.withHeader live fresh) p ptr bytes.length
  /-- The payload in that slot is the actual unlocking token's data. -/
  payload : Output.Holds u.mem fresh ptr (ptr + word bytes.length) bytes
  /-- Every protected caller read retains its initial value. -/
  reads : ∀ a k, Protected live low sp (r 9) a k → readLE u.mem a k = readLE m a k

/-- Any successful return with the specified output footprint
supplies the verifier's saved fields and an empty backup stack. -/
theorem UnlockingCall.afterEffects
    (start : UnlockingCall base sp fs canary r m s)
    (tls : t.fsBase = fs) (restored : GetOp.Restored s.regs t.regs)
    (effects : Eval.Numeric.Effects live s.regs low sp (r 9) s.mem t.mem)
    (status : Status p sp (r 9)) (depth : sp = low + 136) (frame : Span live sp 2640) :
    Unlocked live base sp low fs canary r m t ∧
    t.regs 4 = sp + 1856 ∧ t.regs 5 = sp + 2624 ∧
    Output.Header t.mem (sp + 2016) 0 0 0 := by
  obtain ⟨args, same, saved, inputs, vectors, selected⟩ := start
  obtain ⟨top, _, bp, _, _, _, err⟩ := restored
  have fixed := callFixed args (.inl rfl) effects status depth frame
  have keep : ∀ a k, Protected live low sp (r 9) a k → readLE t.mem a k = readLE m a k :=
    fun a k safe => (callRead args (.inl rfl) effects safe).trans (same a k safe.2.2)
  obtain ⟨_, _, stack, rbp, error, _, _⟩ := args
  rw [stack, BitVec.add_assoc] at top
  refine ⟨⟨tls, err.trans error, ?_, ?_, ?_, ?_, keep⟩, top, bp.trans rbp, ?_⟩
  · simp (disch := decide) only [Saved, fixed]
    exact saved
  · simp (disch := decide) only [Inputs, fixed]
    exact inputs
  · rw [fixed _ _ (by decide) (by decide) (by decide) (by decide)]
    exact selected
  · rw [fixed _ _ (by decide) (by decide) (by decide) (by decide)]
    exact vectors.1
  simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, fixed]
  exact vectors.2.2.2.2

/-- The actual first return supplies the original verifier registers
and slots needed to pass the occupied stack to the second call. -/
theorem UnlockPushed.restored
    (h : UnlockPushed p live response bias move sp low fs (r 9) buf fresh ptr bytes s t)
    (start : UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s)
    (status : Status p sp (r 9)) (depth : sp = low + 136) (frame : Span live sp 2640) :
    Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m t ∧
    t.regs 4 = sp + 1856 ∧ t.regs 5 = sp + 2624 ∧
    Output.Header t.mem (sp + 1984) fresh (fresh + 24) (fresh + 24) ∧
    Output.Header t.mem (sp + 2016) 0 0 0 := by
  obtain ⟨_, _, _, _, tls, restored, _, header, _, effects⟩ := h
  obtain ⟨saved, top, bp, backup⟩ := start.afterEffects tls restored effects status depth frame
  rw [start.1.2.2.2.2.2.1] at header
  exact ⟨saved, top, bp, header, backup⟩

/-- The writes preparing the locking call miss the stack slot and
all bytes of its copied payload. -/
theorem UnlockPushed.holds
    (h : UnlockPushed p live response bias move sp low fs (r 9) buf fresh ptr bytes s t)
    (frame : Span live sp 2640) (writes : Framed t.mem u.mem sp 2568) :
    Output.Holds u.mem fresh ptr (ptr + word bytes.length) bytes := by
  obtain ⟨_, array, storage, _, _, _, _, _, item, _⟩ := h
  have caller : Span live sp 2568 := by simpa using frame.field 0 2568 (by decide)
  have protect := caller.mono (fun a ha => show StackCopy.withHeader live fresh a from .inl ha)
  exact ⟨VectorFrame.header writes (array.apart caller).flip item.1,
    fun _ hi => (writes.byte (storage.apart protect).flip hi).trans (item.2 _ hi)⟩

end BtcLean.Impl.ISA.X86.Verify
