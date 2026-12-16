import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDriverReturn
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchBase

/-!
  # The x86-64 signing caller during ordinary hashing

  Checked claims:
  * The input edits, allocation and driver entry retain both original verifier links.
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

/-- The signer keeps its saved caller and the original engine. -/
structure SignerFrame (u x : State) : Prop where
  /-- The upper verifier frame and its inputs agree with entry. -/
  upper : CheckUpper u.mem x.mem
  /-- The selected code and external memory survive. -/
  kept : Core.Heap.Preserved live old 296 u.mem x.mem
  /-- FS remains the actual thread-local base. -/
  fs : x.fsBase = u.fsBase
  /-- The saved verifier base pointer is the original one. -/
  base : readLE x.mem (signingSP + 240) 8 = removalSP + 160
  /-- The signer can return to the verifier at +101. -/
  link : readLE x.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101

/-- The two working headers end below the verifier. The cloned
records and pointer tables are above its earlier objects. -/
theorem SigningReady.upper (ready : SigningReady body i method ptr code.length z w)
    (cut : SigningCut u v 107) (exit : StripReturned ptr code v t)
    (entry : CloneAt body i method ptr code t a) (start : CloneRequest body a b)
    (copy : CloneCopied body i method ptr code a b z) : CheckUpper u.mem w.mem := by
  intro addr len lo hi
  have bound := hi.trans (by decide : patternPtr.toNat ≤ 2 ^ 64)
  have top := hi.trans (by decide : patternPtr.toNat ≤ 0x4070000)
  have apt : Span permissions.readable addr len := (readable top).mono (fun _ h => h.2)
  have apart : ∀ {base : Word} {n : Nat}, base.toNat + n ≤ (removalSP + 160).toNat →
      DisjointRead base n addr len :=
    fun room => separate (le_trans room (by decide)) bound (.inl (room.trans lo))
  have init : DisjointRead cloneSP 256 addr len := apart (by decide)
  rw [ready.frame _ _ apt (apart (by decide)) (apart (by decide)),
    copy.kept _ _ apt (apart (by decide)), start.mem,
    DisjointRead.read_store (apart (by decide))]
  erw [(init.storeField 64 8 (by decide)).read_store, cloneInitial_frame _ _ init]
  rw [entry.call.frame _ _ (apart (by decide)), exit.frame _ _ (apart (by decide)),
    cut.mem, signingSaved_frame _ _ (apart (by decide))]

/-- The original operands and saved caller survive into the hash driver. -/
theorem SigningWriter.signer (writer : SigningWriter tx i hash sig method w g x)
    (cut : SigningCut u v 107) (exit : StripReturned ptr code v t)
    (entry : CloneAt tx.body i method ptr code t a) (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method ptr code a b z)
    (ready : SigningReady tx.body i method ptr code.length z w)
    (req : SigningRequest w k) (grant : SigningGrant scratch k g) : SignerFrame u x := by
  obtain ⟨_, _, _, _, bp, link, _⟩ := ready.frame.slots copy.slots
  have kept := ((entry.call.kept exit cut).trans (start.kept copy.kept)).trans
    (ready.frame.kept.trans writer.held.kept)
  have above {addr : Word} {len : Nat} (lo : (signingSP + 240).toNat ≤ addr.toNat)
      (hi : addr.toNat + len ≤ patternPtr.toNat) : readLE x.mem addr len = readLE w.mem addr len :=
    writer.held _ _
      (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
      (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
      (separate (by decide) (hi.trans (by decide)) (.inr (hi.trans (by decide))))
  refine ⟨?_, kept, ?_, (above le_rfl (by decide)).trans bp,
    (above (by decide) (by decide)).trans link⟩
  · intro addr len lo hi
    exact (above (le_trans (by decide) lo) hi).trans
      (ready.upper cut exit entry start copy addr len lo hi)
  rw [writer.call.caller.2.2.2.1, grant.caller.2.2.2.2.1, req.caller.2.2.2.1,
    ready.caller.2.2.2.1, copy.tls, entry.call.caller.2.2.2.1, exit.tls, cut.caller.2.2.2.1]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
