import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyPrepare

/-!
  # The concrete transaction writer invocation

  Checked claims:
  * The body, writer, mode and scratch slice reach the linked
    transaction encoder under the same argument saves.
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

/-- At the call, the body and receiver are actual arguments and
the frame contains the linked release closure. -/
structure BodyCall (b t : State) : Prop where
  /-- The entire continuation runs under the checked permissions. -/
  trace : CheckedTrace (hashAccess permissions) b t
  /-- The call reaches the linked writer. -/
  pc : t.pc = btcdAMD64TxEncodeBodyBase
  /-- The body starts on the preserved thread with the pushed link. -/
  caller : t.regs 4 = poolSP ∧ t.regs 5 = serializerSP + 152 ∧
    t.regs 14 = 0x6000 ∧ t.fsBase = b.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The receiver points to the original modified message. -/
  tx : t.regs 0 = signingSP + 72
  /-- The interface pair supplies the dynamic writer. -/
  writer : t.regs 3 = writerPtr ∧ t.regs 1 = hashPtr
  /-- The protocol and encoding select the base transaction format. -/
  mode : t.regs 7 = 0 ∧ t.regs 6 = 1
  /-- The scratch slice has the allocated pointer and both measured counts. -/
  slice : t.regs 8 = buffer ∧ t.regs 9 = 8 ∧ t.regs 10 = 8
  /-- Memory agrees with the release setup and call stores. -/
  mem : t.mem = serializerStack b.mem

/-- The five actual reloads and three live buffer words supply the
eight registers at the body call, with the same saved link. -/
theorem ScratchAt.invoke (before : ScratchAt method k b) :
    ∃ t, BodyCall b t := by
  obtain ⟨z, steps, site, sp, bp, thread, seg, lo, hi, ptr, bound, mem⟩ := before.prepare
  have img := SigningSerial.encoder before.linked
  have write : UserSpan permissions.writable serializerSP 152 := writable (by decide) (by decide)
  have mapped := (serializerActive_frame b.mem).mapped (missesText write img.2.1) img.1
  rw [← mem] at mapped
  obtain ⟨_, t, call, pc, stack, base, gor, fs, l, h, tx, table, obj, proto, mode, dx,
      len, cap, pushed⟩ :=
    serializerBody (f := z.flags) (fs := z.fsBase) mapped img.2.1
      (readable (by decide)) (writable (by decide) (by decide)) sp
  rw [← site] at call
  rw [mem] at tx table obj proto mode pushed
  have saved := before.slots.active
  rw [saved.protocol] at proto
  rw [saved.mode] at mode
  obtain ⟨_, oldBP, oldG, _, oldL, oldH⟩ := before.caller
  exact ⟨t, hashAccess_trace (steps.trans call), pc,
    ⟨stack, base.trans (bp.trans oldBP), gor.trans (thread.trans oldG), fs.trans seg,
      l.trans (lo.trans oldL), h.trans (hi.trans oldH)⟩, tx.trans saved.tx,
    ⟨table.trans saved.table, obj.trans saved.receiver⟩,
    ⟨proto, mode⟩, ⟨dx.trans ptr, len, cap.trans bound⟩, pushed⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
