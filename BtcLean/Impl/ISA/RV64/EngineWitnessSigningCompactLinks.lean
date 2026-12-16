import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactReply

/-!
  # RV64 CompactSize linkage through the SHA response

  Checked claims:
  * The actual count send stores its own link and preserves its caller link.
  * Neither link is in the SHA spill area, including the fourth optional spill.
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

/-- The count emission leaves two live links, each outside the
actual payload and distinct from the argument spills. -/
def CompactLinks (sp link : Word) (m heap : Memory) : Prop :=
  readLE heap sp 8 = link ∧ readLE heap (sp + 40) 8 = readLE m (sp + 40) 8

/-- The count bytes do not disturb the two links across the frame. -/
theorem CompactSend.links (sent : CompactSend sp link n s t)
    (entry : CompactEntry sp link n s) : CompactLinks sp link s.mem t.mem := by
  have hi := entry.room.2.1.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have high : 0x9000 ≤ buffer.toNat := by decide
  have pos : (sp + 40).toNat = sp.toNat + 40 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 40 < 2 ^ 64; omega)
  have frame := compactBytes_frame (m := compactSaved s.mem sp link writerPtr hashPtr buffer)
    buffer (word n)
  rw [CompactLinks, sent.mem, frame _ _ (separate (by decide) (by omega) (.inr (by omega))),
    frame _ _ (separate (by decide) (by omega) (.inr (by omega)))]
  obtain ⟨first, second⟩ := compactSaved_links s.mem sp link writerPtr hashPtr buffer
  rw [show sp + 0 = sp from BitVec.add_zero _] at first
  exact ⟨first, second⟩

/-- The live links flank the SHA function's entire caller spill area. -/
theorem CompactLinks.after (links : CompactLinks sp link s.mem t.mem)
    (entry : CompactEntry sp link n s) (sent : CompactSend sp link n s t)
    (reply : ShaWriteGrant scratch (compactLink (word n)) prior payload t u) :
    CompactLinks sp link s.mem u.mem := by
  have frame := reply.frame
  rw [sent.caller.1, sent.args.1] at frame
  have lo := entry.room.1
  have hi := entry.room.2.1.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have high : 0x9000 ≤ hashPtr.toNat := by decide
  have low : (0x7000 : Word).toNat = 0x7000 := by decide
  have pos : (sp + 40).toNat = sp.toNat + 40 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 40 < 2 ^ 64; omega)
  have spill : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  rw [CompactLinks, frame _ _ (separate (by omega) (by omega) (.inl (by omega)))
      (separate (by omega) (by omega) (.inr (by omega)))
      (separate (by decide) (by omega) (.inr (by omega))),
    frame _ _ (separate (by omega) (by omega) (.inl (by omega)))
      (separate (by omega) (by omega) (.inl (by omega)))
      (separate (by decide) (by omega) (.inr (by omega)))]
  exact links

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
