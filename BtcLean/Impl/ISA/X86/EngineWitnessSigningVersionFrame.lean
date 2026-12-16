import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionSlots

/-!
  # The first body call preserves its caller

  Checked claims:
  * All setup writes and the return link exclude the
    deferred release and digest fields.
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
open BtcLean.Impl.Btcd.RiscV (readLE_store32)

variable {q r : State}


/-- The body uses only 192 stack bytes including the new link,
plus the first four bytes of the scratch area. -/
def VersionFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead versionSP 192 a n → DisjointRead buffer 4 a n →
    readLE heap a n = readLE m a n

/-- Both the indirect call and the scratch store preserve every
read outside their two regions. -/
theorem VersionCall.frame {v : UInt32} (call : VersionCall v q d) :
    VersionFrame q.mem d.mem := by
  intro a n stack area
  erw [call.mem, versionPush, (stack.storeField 0 8 (by decide)).read_store,
    versionBuffer, area.read_store]
  exact versionLocals_frame _ _ _ (stack.storeField 8 184 le_rfl)

/-- The precise call frame fits inside the whole encoder footprint. -/
theorem VersionFrame.encoder (frame : VersionFrame m heap) : SerializerFrame m heap := by
  intro addr n stack gap
  exact frame _ _ (stack.storeField (shaScratch versionSP) 192 (by decide))
    (gap.storeField 0 4 (by decide))

/-- The caller's release flag and both slice triples are above even
the last saved capacity. No part of the deferred release changes. -/
theorem VersionFrame.active (frame : VersionFrame m heap) (defer : ActiveDefer m) :
    ActiveDefer heap := by
  unfold ActiveDefer
  unfold VersionFrame at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact defer

/-- The encoder's saved inputs and the original four-byte method
remain above the last body spill. -/
theorem VersionFrame.slots (frame : VersionFrame m heap) (slots : SerializerSlots method m) :
    SerializerSlots method heap := by
  constructor
  case upper =>
    unfold CallbackSlots
    simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame _ _]
    exact slots.upper
  all_goals rw [frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))]
  exacts [slots.saved, slots.link, slots.tx, slots.table, slots.receiver, slots.protocol,
    slots.mode, slots.tag]

/-- The two regions also fit the cumulative driver footprint, which
preserves the loaded code and runtime descriptors. -/
theorem VersionFrame.driver (frame : VersionFrame m heap) : HashFrame m heap 392 := by
  intro a n stack gap
  exact frame a n (stack.storeField (shaScratch versionSP) 192 (by decide))
    (gap.storeField 384 4 (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
