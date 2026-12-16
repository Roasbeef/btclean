import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionEntry

/-!
  # The saved body arguments

  Checked claims:
  * Both caller links and all eight argument fields survive
    the first write and the indirect call.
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


open BtcLean.Serialize

/-- The body can recover its two links, original transaction and
writer, base-mode selectors and scratch slice from the stack. -/
def BodySlots (m : Memory) : Prop :=
  readLE m versionSP 8 = btcdAMD64TxEncodeBodyBase + 139 ∧
  readLE m (bodySP + 112) 8 = serializerSP + 152 ∧
  readLE m (bodySP + 120) 8 = btcdAMD64TxEncodeBase + 319 ∧
  readLE m (bodySP + 128) 8 = signingSP + 72 ∧
  readLE m (bodySP + 136) 8 = writerPtr ∧ readLE m (bodySP + 144) 8 = hashPtr ∧
  (readLE m (bodySP + 152) 4).truncate 32 = 0 ∧
  (readLE m (bodySP + 156) 4).truncate 32 = 1 ∧
  readLE m (bodySP + 160) 8 = buffer ∧ readLE m (bodySP + 168) 8 = 8 ∧
  readLE m (bodySP + 176) 8 = 8

/-- All the saved fields use their own store, while the original
+319 continuation remains between the spill groups. -/
theorem versionPush_slots (v : UInt32)
    (link : readLE m poolSP 8 = btcdAMD64TxEncodeBase + 319) : BodySlots (versionPush m v) := by
  dsimp only [BodySlots, versionPush, versionBuffer, versionLocals, versionSlice,
    versionSaved, versionArgs, versionStart, versionFrame]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, readLE_store64, readLE_store32,
      show bodySP + 120 = poolSP by decide, link]
  decide

/-- The actual source pointer and count at SHA entry read the
independent four-byte encoding of the original version. -/
theorem VersionCall.argument {v : UInt32} (call : VersionCall v q d) :
    ShaReply.argument d.mem (d.regs 3) (d.regs 1) = Codec.encode v := by
  rw [call.args.2.1, call.args.2.2.1]
  apply SerializerWord.read32
  rw [call.mem, versionPush, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    versionBuffer, readLE_store32]
  simp

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
