import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireCountRequest

/-!
  # Two protected words across the RV64 count call

  Checked claims:
  * The five-byte scratch writes preserve the saved caller link.
  * The SHA spills preserve links on both sides.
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

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The count bytes do not disturb the two links across the frame. -/
theorem WireCountSend.links (sent : WireCountSend sp link n s t)
    (entry : WireCountEntry sp link n s) : CompactLinks sp link s.mem t.mem := by
  have hi := entry.room.2.1.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have high : 0x9000 ≤ buffer.toNat := by decide
  have pos : (sp + 40).toNat = sp.toNat + 40 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 40 < 2 ^ 64; omega)
  have frame := wireCountBytes_frame
    (m := compactSaved s.mem sp link writerPtr hashPtr buffer) n
  rw [CompactLinks, sent.mem, frame _ _ (separate (by decide) (by omega) (.inr (by omega))),
    frame _ _ (separate (by decide) (by omega) (.inr (by omega)))]
  obtain ⟨first, second⟩ := compactSaved_links s.mem sp link writerPtr hashPtr buffer
  rw [show sp + 0 = sp from BitVec.add_zero _] at first
  exact ⟨first, second⟩

/-- The measured stack leaves room for the writer's spill area. The
earlier caller link immediately above it is preserved as well. -/
theorem WireCountSend.after (sent : WireCountSend sp link n s t)
    (entry : WireCountEntry sp link n s)
    (reply : ShaWriteGrant scratch (wireCountLink n) prior payload t u) :
    CompactLinks sp link s.mem u.mem := by
  obtain ⟨start, endAt, _⟩ := entry.room
  have lo : 0x7000 ≤ sp.toNat := by omega
  have hi : sp.toNat + 40 ≤ serializerSP.toNat := by omega
  have full := hi.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have pos : (sp + 40).toNat = sp.toNat + 40 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 40 < 2 ^ 64; omega)
  have upper : WireAbove t.mem u.mem (sp.toNat + 40) :=
    reply.above sent.caller.1 sent.args.1 lo hi
  have above : (sp + 40).toNat + 8 ≤ hashPtr.toNat :=
    le_trans (by omega : (sp + 40).toNat + 8 ≤ serializerSP.toNat) (by decide)
  rw [CompactLinks, reply.savedLink sent.caller.1 sent.args.1 lo hi, upper pos.ge above]
  exact sent.links entry

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
