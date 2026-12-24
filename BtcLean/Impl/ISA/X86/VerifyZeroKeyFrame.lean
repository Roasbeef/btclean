import BtcLean.Impl.ISA.X86.VerifyZeroKeyStorage

/-!
  # Caller fields after the x86-64 empty-key backup

  The interpreter delivered a signature and a null key. Only the
  enabled path publishes a saved array. The caller arguments survive
  the spills on both branches.

  Checked claims:
  * The saved witness, status and script arguments remain unchanged.
  * The active array still holds the original signature and empty key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- The verifier preserves these fields from the two branches
through the second interpreter call. -/
structure ZeroKeyRetained (flags : Script.Flags) (signature : List UInt8)
    (m : Memory) (u : State) : Prop where
  /-- The original caller and saved arguments survive. -/
  args : Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee (flagRegisters flags) m u
  /-- The active vector still owns exactly both occupied slots. -/
  main : ItemStack permissions live u.mem sp (Core.SequencePool.headers 2) 2
    (zeroKeyItems signature)
  /-- Protected caller reads and linked images agree with the entry memory. -/
  frame : LockFrame permissions live low sp (registers 9) m u.mem
  /-- The service counter and bulk-copy import are unchanged. -/
  supply : Supply u.mem 2
  /-- The saved selector records exactly the original bit. -/
  bit : (readLE u.mem (sp + 1896#64) 4).truncate 32 = if flags.p2sh then 1 else 0
  /-- The backup header contains either the published bounds or three zeros. -/
  backup : Output.Header u.mem (sp + 2016) (if flags.p2sh then vector else 0)
    (if flags.p2sh then vector + 48 else 0) (if flags.p2sh then vector + 48 else 0)
  /-- The enabled path owns both saved elements with their original contents. -/
  stored : flags.p2sh = true → ZeroKeyStored u.mem signature

/-- The saved arguments live above the spills, outside the
new saved header. Their values survive both sets of stores. -/
private theorem fixed (preserve : Heap.Preserved (occupied vector) sp 1920 m heap)
    (writes : Framed heap out (sp + 2016) 24)
    (off : Word) (k : Nat) (lo : 1920 ≤ off.toNat) (hi : off.toNat + k ≤ 2632)
    (gap : off.toNat + k ≤ 2016 ∨ 2040 ≤ off.toNat) :
    readLE out (sp + off) k = readLE m (sp + off) k := by
  have liveAt : Span live sp 2632 := held (by decide)
  refine (writes _ _ ?_).trans (preserve _ _ (initial ?_) ?_)
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 24 ≤ (2 ^ 64 - 2016 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  · simpa using liveAt.field off.toNat k hi
  intro i bound
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A return through either branch retains the original stack
and all inputs required for the next interpreter call. -/
theorem zeroKeyRestored (h : ZeroKeyStack flags signature m t)
    (preserve : Heap.Preserved (occupied vector) sp 1920 t.mem heap)
    (writes : Framed heap u.mem (sp + 2016) 24)
    (tls : u.fsBase = 0x6000) (regs : Live sp (registers 9) u.regs) :
    Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee (flagRegisters flags) m u ∧
    ItemStack permissions live u.mem sp (Core.SequencePool.headers 2) 2
      (zeroKeyItems signature) ∧
    LockFrame permissions live low sp (registers 9) m u.mem := by
  have prior : Heap.Preserved live sp 2632 t.mem u.mem := fun _ _ area gap =>
    (writes _ _ (gap.storeField 2016 24 (by decide))).trans
      (preserve _ _ (initial area) (stackPrefix gap (by decide)))
  have keep : ∀ a k, Protected live low sp (registers 9) a k →
      readLE u.mem a k = readLE m a k :=
    fun _ _ safe => (prior _ _ safe.1 safe.2.2.1).trans (h.frame.1 _ _ safe)
  obtain ⟨_, _, saved, inputs, selected, main, _⟩ := h.args
  refine ⟨⟨tls, regs.2.2, ?_, ?_, ?_, ?_, keep⟩, ?_, keep, ?_⟩
  · simp (disch := decide) only [Saved, fixed preserve writes]
    exact saved
  · simp (disch := decide) only [Inputs, fixed preserve writes]
    exact inputs
  · rw [fixed preserve writes _ _ (by decide) (by decide) (by decide)]
    exact selected
  · rw [fixed preserve writes _ _ (by decide) (by decide) (by decide)]
    exact main
  · have original := zeroKeyStack h preserve
    exact original.after (VectorFrame.header writes
      (separate (by decide) (by decide) (by decide)) original.header)
      (fun _ _ gap => writes _ _ (gap _ _ (held (by decide))))
  intro a code image ex span
  exact prior.mapped span (Eval.Payload.textAway (writable (by decide) (by decide)) ex)
    (h.frame.2 image ex span)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
