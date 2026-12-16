import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLockGrant

/-!
  # The complete x86-64 base transaction in SHA

  Checked claims:
  * The body epilogue restores both nil words and returns through the measured +319 link.
  * The original serializer entry supplies the still-installed pool images.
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

/-- The outer serializer has the entire transaction and an armed release. -/
structure BodyReturned (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q z : State) : Prop where
  /-- The full transaction and pending release are preserved. -/
  ctx : WireBody tx i hash sig method ptr q z.mem
  /-- The stream contains the exact base transaction encoding. -/
  ready : WireWriter z.mem (Codec.encode ctx.effective)
  /-- The pool handle and methods are those installed before body encoding. -/
  pool : PoolImages z.mem
  /-- The reached body call returns to the deferred release. -/
  pc : z.pc = btcdAMD64TxEncodeBase + 319
  /-- The actual BP and SP restore the outer encoder. -/
  caller : z.regs 4 = serializerSP ∧ z.regs 5 = serializerSP + 152 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = q.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- Both error words are nil. -/
  result : z.regs 0 = 0 ∧ z.regs 3 = 0

/-- The actual response reaches the outer caller with the completed
body and original pool resources through the measured return. -/
theorem LockWritten.exit (done : LockWritten tx i hash sig method ptr q v)
    (pool : PoolImages q.mem) :
    ∃ z, Returns (hashAccess done.ctx.space.outputs.grant) v (· = z) ∧
      BodyReturned tx i hash sig method ptr q z := by
  have img := SigningSerial.bodyEncoder done.ready.linked
  have prev := CloneOutput.prior done.ctx.space
  obtain ⟨top, gor, seg, low, high⟩ := done.caller
  obtain ⟨before, z, path, fetch, step, pc, back, bp, thread, fs, lo, hi, mem, tag, obj⟩ :=
    wireLockReturn (p := hashAccess done.ctx.space.outputs.grant) (f := v.flags) (fs := v.fsBase)
      (btcdAMD64TxEncodeBase + 319) img.1
      (img.2.1.mono (fun a h => ⟨h.1, .inl (prev.1 a h.2)⟩))
      (cloneRead (p := done.ctx.space.outputs.grant) prev (by decide)) top done.ctx.saved.2.1
      (by decide)
  rw [← done.pc] at path
  refine ⟨z, ⟨before, z, path, fetch, step, rfl⟩, mem.symm ▸ done.ctx, ?_,
    mem.symm ▸ pool.after (done.ctx.frame.kept (by decide)), pc,
    ⟨back, bp.trans done.ctx.saved.1, thread.trans gor, fs.trans seg, lo.trans low,
      hi.trans high⟩, tag.trans done.result.1, obj.trans done.result.2⟩
  change WireWriter z.mem (Codec.encode done.ctx.effective)
  rw [mem]
  exact done.ready

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
