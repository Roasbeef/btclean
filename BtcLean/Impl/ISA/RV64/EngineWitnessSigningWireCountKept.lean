import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireCountUpdate

/-!
  # The RV64 output count frame

  Checked claims:
  * The count helper retains the caller and the edited transaction.
  * The upper memory bound holds for all three encoding widths.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The body and the live transaction header are above both the
count frame and the spill area of the underlying SHA method. -/
theorem WireCountUpdate.above (run : WireCountUpdate scratch prior sp link n s v) :
    WireAbove s.mem v.mem (sp.toNat + 88) := by
  obtain ⟨t, u, sent, _, reply, exit⟩ := run.path
  obtain ⟨start, endAt, _⟩ := run.entry.room
  have keep : WireAbove t.mem u.mem (sp.toNat + 40) :=
    reply.above sent.caller.1 sent.args.1 (by omega) (by omega)
  intro a k lo hi
  have high : hashPtr.toNat ≤ buffer.toNat := by decide
  have limit := endAt.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have bound := hashPtr.isLt
  rw [exit.mem, keep (by omega) hi, sent.mem,
    wireCountBytes_frame n _ _ (separate (by decide) (by omega) (.inr (hi.trans high))),
    compactSaved_frame _ _ _ _ _ _ (separate (by omega) (by omega) (.inl lo))]

/-- The four stores and scratch bytes fit the original serializer frame. -/
theorem WireCountSend.bodyFrame (sent : WireCountSend sp link n s t)
    (entry : WireCountEntry sp link n s) : BodyFrame s.mem t.mem := by
  obtain ⟨lo, hi, _⟩ := entry.room
  intro a k stack area
  have sub := stack.storeField (sp.toNat - 0x7000) 88 (by omega)
  have eq : (0x7000 : Word) + word (sp.toNat - 0x7000) = sp := by
    change word 0x7000 + word _ = sp
    unfold word
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le (show 0x7000 ≤ sp.toNat by omega),
      BitVec.ofNat_toNat]
    rfl
  rw [eq] at sub
  rw [sent.mem, wireCountBytes_frame n _ _ area, compactSaved_frame _ _ _ _ _ _ sub]

/-- The body supplies the transaction once, before the count call.
Both transmission phases preserve its live header, arrays and scripts. -/
theorem WireCountUpdate.data (run : WireCountUpdate scratch prior sp link n s v)
    {size : h.length = 20} (limits : TxLimits body)
    (store : ptr = (if sig = h then deletionPtr else 0x9000))
    (data : SerializerData body i method ptr (LegacyInputs.keyHashScript h sig size) s.mem) :
    SerializerData body i method ptr (LegacyInputs.keyHashScript h sig size) v.mem := by
  obtain ⟨t, u, sent, _, reply, exit⟩ := run.path
  have fromCall := (sent.bodyFrame run.entry).transaction limits size store data
  rw [exit.mem]
  apply fromCall.afterWriter limits store
  have lo := run.entry.room.1
  have hi := run.entry.room.2.1
  intro a k stack body
  exact reply.driver sent.caller.1 sent.args.1 (by omega) (by omega) a k stack
    (body.storeField 0 _ (by decide))

/-- Both count-writing stages preserve every protected read,
including the guard and each earlier instruction image. -/
theorem WireCountUpdate.kept (run : WireCountUpdate scratch prior sp link n s v) :
    Core.Heap.Preserved live old 296 s.mem v.mem := by
  obtain ⟨t, u, sent, _, reply, exit⟩ := run.path
  have lo := run.entry.room.1
  have hi := run.entry.room.2.1
  rw [exit.mem]
  exact (sent.bodyFrame run.entry).kept.trans
    (reply.driver sent.caller.1 sent.args.1 (by omega) (by omega)).kept

/-- A count sent from the body encoder leaves its original control
word, live arguments and complete edited arrays intact. -/
theorem WireCountUpdate.restore (run : WireCountUpdate scratch prior inputCountSP link n s v)
    (ctx : WireBody baseMem tx i h sig method ptr s.mem) (limits : TxLimits tx.body) :
    WireBody baseMem tx i h sig method ptr v.mem := by
  apply ctx.restore run.kept _ _ _ (run.data limits ctx.source ctx.data)
  · intro a k lo hi
    exact run.above ((by decide : inputCountSP.toNat + 88 ≤ serializerSP.toNat).trans lo) hi
  · exact run.links.2
  exact run.above (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
