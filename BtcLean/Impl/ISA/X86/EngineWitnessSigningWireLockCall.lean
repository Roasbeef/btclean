import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLockStore

/-!
  # The x86-64 lock-time transmission

  Checked claims:
  * The saved dynamic writer receives the measured bytes at the actual method call.
  * The previous SHA stream, transaction and pending release survive the pushed link.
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

/-- The last live write from the x86-64 transaction body. -/
structure LockCall (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q u : State) : Prop where
  /-- The original working header, caller, transaction and arrays survive. -/
  ctx : WireBody tx i hash sig method ptr q u.mem
  /-- The incoming stream contains all records before the four-byte trailer. -/
  ready : WireWriter u.mem
    (SerializerOutputs.bytes ctx.effective ctx.effective.outputs.val.length)
  /-- The method at the actual interface slot is the SHA method. -/
  pc : u.pc = btcdAMD64ShaWriteBase ∧ u.regs 2 = btcdAMD64ShaWriteBase
  /-- The pushed link points to the checked return block. -/
  link : readLE u.mem (u.regs 4) 8 = btcdAMD64TxEncodeBodyBase + 771
  /-- The method starts with the encoder's thread and segment. -/
  caller : u.regs 4 = bodySP - 8 ∧ u.regs 14 = 0x6000 ∧ u.fsBase = q.fsBase ∧
    u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- The actual source is the first four bytes of the allocated buffer. -/
  args : u.regs 0 = hashPtr ∧ u.regs 3 = buffer ∧ u.regs 1 = 4 ∧ u.regs 7 = 8
  /-- The submitted slice agrees with the original transaction. -/
  bytes : ShaReply.argument u.mem (u.regs 3) (u.regs 1) = Codec.encode tx.body.lockTime

/-- The measured lock time reaches the checked method at the final call. -/
theorem OutputsComplete.lockCall (done : OutputsComplete tx i hash sig method ptr q s) :
    ∃ u, CheckedTrace (hashAccess done.ctx.space.outputs.grant) s u ∧
      LockCall tx i hash sig method ptr q u := by
  obtain ⟨t, trace, ctx, ready, pc, top, gor, seg, low, high, dst, bytes⟩ := done.loadLock
  have img := SigningSerial.bodyEncoder ready.linked
  have prev := CloneOutput.prior done.ctx.space
  obtain ⟨_, _, _, tab, obj, _, _, _, _, room⟩ := ctx.saved
  obtain ⟨_, u, step, site, sp, _, g, fs, lo, hi, ax, bx, cx, di, target, mem⟩ :=
    wireLockCall (p := done.ctx.space.outputs.grant) (r := t.regs)
      (f := t.flags) (fs := t.fsBase) img.1 img.2.1 (cloneRead prev (by decide))
      (cloneRead prev (by decide)) (wireWritable prev (by decide) (by decide))
      top tab ready.table
  rw [← pc] at step
  have push : Framed t.mem u.mem (bodySP - 8) 8 := by
    rw [mem]; exact fun _ _ gap => gap.read_store _ _
  refine ⟨u, hashAccess_trace (trace.trans step),
    ctx.stack push (by decide) (by decide) (separate (by decide) (by decide) (by decide)),
    ready.stack push (by decide) (by decide), ⟨site, target⟩, ?_,
    ⟨sp, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩,
    ⟨ax.trans obj, bx.trans dst, cx, di.trans room⟩, ?_⟩
  · rw [sp, mem, readLE_store64]
  have safe : DisjointRead (bodySP - 8) 8 buffer 4 :=
    separate (by decide) (by decide) (by decide)
  rw [bx, dst, cx, ← bytes, ShaReply.argument, ShaReply.argument]
  apply congrArg List.ofFn
  funext j
  exact congrArg UInt8.ofBitVec (push.byte safe j.isLt)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
