import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactUpdate

/-!
  # The RV64 count service retains the upper caller

  Checked claims:
  * Only the attained frame, scratch and receiver can change.
  * The edited signing transaction remains readable after every count update.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {sp link : Word} {n : Nat}

/-- Each read above a writer's spill limit and below its SHA record
agrees with the corresponding incoming read. -/
def WireAbove (m heap : Memory) (limit : Nat) : Prop :=
  ∀ {a : Word} {k : Nat}, limit ≤ a.toNat → a.toNat + k ≤ hashPtr.toNat →
    readLE heap a k = readLE m a k

/-- The upper stack and all lower addresses of the signing transaction
retain their values through the measured encoding and writer response. -/
theorem CompactUpdate.above (run : CompactUpdate scratch prior sp link n s v) :
    WireAbove s.mem v.mem (sp.toNat + 88) := by
  obtain ⟨t, u, sent, _, reply, exit⟩ := run.path
  have frame := reply.frame
  rw [sent.caller.1, sent.args.1] at frame
  intro a k lo hi
  have low : (0x7000 : Word).toNat = 0x7000 := by decide
  have high : hashPtr.toNat ≤ buffer.toNat := by decide
  have endAt := run.entry.room.2.1.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have bound := hashPtr.isLt
  have eight : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  have start := run.entry.room.1
  rw [exit.mem, frame _ _ (separate (by omega) (by omega) (.inl (by omega)))
      (separate (by omega) (by omega) (.inl (by omega)))
      (separate (by decide) (by omega) (.inr hi)), sent.mem,
    compactBytes_frame _ _ _ _ (separate (by decide) (by omega) (.inr (hi.trans high))),
    compactSaved_frame _ _ _ _ _ _ (separate (by omega) (by omega) (.inl lo))]

/-- The four stores and scratch bytes fit the original serializer frame. -/
theorem CompactSend.bodyFrame (sent : CompactSend sp link n s t)
    (entry : CompactEntry sp link n s) : BodyFrame s.mem t.mem := by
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
  rw [sent.mem, compactBytes_frame _ _ _ _ area, compactSaved_frame _ _ _ _ _ _ sub]

/-- The body supplies the transaction once, before the count call.
Both transmission phases preserve its live header, arrays and scripts. -/
theorem CompactUpdate.data (run : CompactUpdate scratch prior sp link n s v)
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

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
