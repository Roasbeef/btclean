import BtcLean.Impl.ISA.RV64.MultisigReplies

/-!
  # The signature hash in the walk of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * The call of calcSignatureHash returns the legacy signature hash of the
    script code in a new buffer, and it keeps the memory facts of the walk.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend.TxRead (count)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost : Nat} {flags : Script.Flags} {script code : List UInt8} {start m : Memory}
  {l : List (Nat × Word)} {recs : List Word} {s : State} {method : UInt8}

/-- A decoded list lies at its address. -/
theorem stored_argument {at_ len : Word} {bytes : List UInt8}
    (value : ShaReply.argument m at_ len = bytes) : Deletion.Stored at_ bytes m := by
  intro i hi
  subst value
  simp [ShaReply.argument]

/-- The hash call returns the signature hash. -/
theorem digest_run (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 56 648 = true)
    (pc : s.pc = btcdRV64CalcSignatureHashBase)
    (back : s.regs 1 = btcdRV64OpCheckMultiSigBase + 2110) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread)
    (slice : s.regs 10 = src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word cap)
    (kind : s.regs 13 = method.toBitVec.zeroExtend 64) (tx : s.regs 14 = c.vm + 8)
    (idx : s.regs 15 = word index) (parses : Spend.Parses code)
    (valid : index < count start (c.vm + 8 + 8))
    (room : cost + Legacy.callCost H S code.length start (c.vm + 8) ≤ H.room start)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S) :
    Served p lib (fun t => Resumed p H I sp depth c flags start keys sigs recs src cap code cost
      l (btcdRV64OpCheckMultiSigBase + 2110) 48
        (Legacy.callCost H S code.length start (c.vm + 8)) s.mem t ∧
      (t.regs 11 = 32 ∧ t.regs 12 = 32) ∧
      Deletion.Stored (t.regs 10) (legacyBody code (Spend.TxRead.body start (c.vm + 8)) index
        method.toUInt32).val t.mem ∧
      Source p H ⟨sp, depth, 648⟩ t.mem (t.regs 10) 32) s := by
  obtain ⟨legacy, limits⟩ := env.legacy_site frame h.paused.frame h.coded
  obtain ⟨-, body, ins, price⟩ := env.tx_same (size := code.length) h.paused.frame
  have used := h.paused.grown.room
  have low : sp - word 240 + 240 = sp := BitVec.sub_add_cancel _ _
  have entry : Legacy.Entry (hashCall sp c src cap index) code method s := {
    pc := pc
    back := back
    stack := stack.trans low.symm
    thread := thread
    slice := slice
    kind := kind
    tx := tx
    index := idx }
  refine (Legacy.calcSignatureHash_run entry legacy limits parses (by
      change index < count s.mem (c.vm + 8 + 8)
      rw [ins]
      exact valid) (by
      change Legacy.callCost H S code.length s.mem (c.vm + 8) ≤ _
      rw [price]
      omega) moves alloc make copies hashes).mono fun t done => ?_
  have grown := done.grown
  change H.Grown (Legacy.callCost H S code.length s.mem (c.vm + 8)) _ _ at grown
  rw [price] at grown
  have shift : sp - word 240 + 248 = sp + word 8 := by
    rw [show (248 : Word) = 240 + 8 by decide, ← BitVec.add_assoc]
    exact congrArg (· + 8) (BitVec.sub_add_cancel _ _)
  have spent : GoSpent H sp [(sp + word 8, 48)] (Legacy.callCost H S code.length start (c.vm + 8))
      s.mem t.mem := by
    refine ⟨grown, fun x safe off => done.kept x ?_ ?_⟩
    · change H.Safe (sp - word 240 + 240) s.mem x
      rwa [low]
    change 48 ≤ (x - (sp - word 240 + 248)).toNat
    rw [shift]
    exact off _ (.head _)
  refine ⟨⟨⟨done.pc, done.stack.trans low, done.thread⟩, h.call frame spent inner (by decide),
    spent⟩, done.size, ?_, done.read, ⟨done.read.1, fun i hi => ?_⟩, done.read.1, fun i hi => ?_⟩
  · have digest := done.digest
    change ShaReply.argument t.mem (t.regs 10) 32 =
      (legacyBody code (Spend.TxRead.body s.mem (c.vm + 8)) index method.toUInt32).val at digest
    rw [body] at digest
    exact stored_argument digest
  · exact GoHeap.fresh_safe h.paused.frame.used.whole (done.fresh i hi) (done.live i hi)
  exact h.paused.frame.used.free_off h.paused.frame.held (done.fresh i hi)

end BtcLean.Impl.ISA.RV64.Multisig
