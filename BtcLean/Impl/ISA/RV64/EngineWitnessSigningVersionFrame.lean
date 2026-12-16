import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionEntry

/-!
  # The RV64 version caller after dispatch

  Checked claims:
  * The +112 gap in the spill area still contains the outer return address.
  * The checked stores preserve the deferred release, installed methods and digest.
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

variable {v : UInt32}

/-- The version request has the exact measured frame. -/
theorem VersionCall.frame (call : VersionCall v d t) : VersionFrame d.mem t.mem :=
  call.mem.symm ▸ versionBuffer_frame _ _

/-- The first call changes only bytes already covered by the encoder frame. -/
theorem VersionFrame.encoder (frame : VersionFrame m heap) : BodyFrame m heap := by
  intro addr n stack area
  exact frame addr n (stack.storeField (bodySP.toNat - 0x7000) 176 (by decide))
    (area.storeField 0 4 (by decide))

/-- The two version writes do not touch the installed images. -/
theorem VersionFrame.kept (frame : VersionFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n access safe
  refine frame x n (outside (by decide) (by decide) access safe) ?_
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ buffer.toNat := by decide
  have top : buffer.toNat + 4 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- The fresh release flag and both slice headers lie above the version spill area. -/
theorem VersionFrame.active (frame : VersionFrame m heap) (prior : ActiveDefer m) :
    ActiveDefer heap := by
  unfold ActiveDefer
  unfold VersionFrame at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact prior

/-- The outer encoder link lies between the two spill groups. -/
theorem versionBuffer_link (m : Memory) (v : UInt32) :
    readLE (versionBuffer m v) serializerSP 8 = readLE m serializerSP 8 := by
  rw [versionBuffer, versionBytes_frame _ _ _ _ (separate (by decide) (by decide) (by decide))]
  rw [show serializerSP = bodySP + 112 by decide]
  dsimp only [versionLocals, versionStart, versionFrame, versionArgs]
  simp (disch := decide) only [DisjointRead.read_field]

/-- The active body slots all survive the four-byte scratch store. -/
theorem VersionCall.saved (call : VersionCall v d t) : BodySlots t.mem := by
  rw [call.mem, versionBuffer]
  have keep := versionBytes_frame (m := versionLocals d.mem) buffer v.toBitVec
  unfold BodySlots
  unfold Framed at keep
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [keep]
  exact versionLocals_slots _

/-- Both links, the encoder's higher spill slots and the signing tag remain intact. -/
theorem VersionCall.slots (call : VersionCall v d t) (prev : SerializerSlots method d.mem) :
    SerializerSlots method t.mem := by
  constructor
  · rw [call.mem, versionBuffer_link, prev.link]
  all_goals rw [call.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))]
  exacts [prev.outer, prev.tx, prev.table, prev.receiver, prev.protocol, prev.mode, prev.tag]

/-- All eight initial words and the zero tail are in the unchanged upper area. -/
theorem VersionFrame.initial (frame : VersionFrame m heap) (init : HashInitial m hashPtr) :
    HashInitial heap hashPtr := by
  constructor
  · intro j
    have width : (word (4 * j.val)).toNat = 4 * j.val := Nat.mod_eq_of_lt (by omega)
    have lo : serializerSP.toNat + 200 ≤ hashPtr.toNat := by decide
    have hi : hashPtr.toNat + 120 ≤ buffer.toNat := by decide
    have last := buffer.isLt
    have pos : (hashPtr + word (4 * j.val)).toNat = hashPtr.toNat + (word (4 * j.val)).toNat :=
      BitVec.toNat_add_of_lt (by omega)
    rw [frame.encoder.read (by omega) (by omega)]
    exact init.1 j
  intro j lo hi
  exact (frame.encoder.byte (by decide) (by decide) hi).trans (init.2 j lo hi)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
