import BtcLean.Impl.ISA.X86.EngineWitnessFlagHashCall
import BtcLean.Impl.ISA.X86.EngineWitnessSingleReturn

/-!
  # The x86-64 signing mode test on the selected transaction

  The low mode bits and actual output count select the two paths.
  Only SINGLE with no output for this input allocates the exceptional
  digest and returns directly to the verifier.

  Checked claims:
  * Both branches retain the original constructor fields.
  * Every exceptional allocation reply leads to the independent
    digest bytes and a measured return to the base verifier.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j t u : State} {sig hash : List UInt8} {input : TxIn}

variable {tx : Tx} {v c : State} {offset : Word} {scratch : Memory}

/-- The measured signing prologue preserves all selected engine fields. -/
theorem signingFields (cut : SigningCut u v offset) (view : ConstructorView m u.mem flags i) :
    ConstructorView m v.mem flags i := by
  apply view.after
  intro addr n read
  rw [cut.mem]
  exact signingSaved_frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- The exceptional result store misses every live caller byte.
The new object lies beyond the protected region. -/
theorem singleRetains (result : SingleReturned b c) (answer : SingleGrant scratch a b)
    (request : SingleRequest v a) (cut : SigningCut u v 75) :
    Core.Heap.Preserved live old 296 u.mem c.mem := by
  apply (answer.kept request cut).trans
  rw [result.mem]
  have block : Storage live permissions.readable singlePtr 1 :=
    ⟨by decide, RV64.EngineWitness.readable (by decide), interval (by decide)
      (fun _ lo _ alive =>
        Nat.not_lt_of_le ((show 0x4000000 ≤ singlePtr.toNat by decide).trans lo) alive.1)⟩
  exact fun _ _ held _ => (block.apart held).flip.read_store _ _

/-- The exceptional allocation and byte store preserve the original
engine, script fields and copied transaction words. -/
theorem singleFields (result : SingleReturned b c) (answer : SingleGrant scratch a b)
    (request : SingleRequest v a) (view : ConstructorView m v.mem flags i) :
    ConstructorView m c.mem flags i := by
  apply view.after
  intro addr n read
  have saved := read.held (bufferCaller (sp := signingSP) (ptr := singlePtr)
    (by decide) (by decide) (by decide)) (bufferCaller (by decide) (by decide) (by decide))
  have store : DisjointRead singlePtr 1 addr n :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  have push : DisjointRead signingSP 8 addr n :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  rw [result.mem, store.read_store, answer.keeps.read saved, request.mem, push.read_store]

/-- A missing SINGLE output yields the exact exceptional digest at
the measured caller. All other inputs reach the linked script path. -/
def SigningBranch (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (hash : List UInt8) (signature : Script.Token) (method : UInt8) (u : State) : Prop :=
  if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    ∃ v a, SigningCut u v 75 ∧ SingleRequest v a ∧
      ∀ scratch, ∃ b c, SingleGrant scratch a b ∧ SingleReturned b c ∧
        ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
          (Script.Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes ∧
        ConstructorView m c.mem flags i ∧ TxFixture.BodyAt c.mem (window 0 + 8) i tx.body ∧
        Core.Heap.Preserved live old 296 m c.mem
  else
    ∃ v, SigningCut u v 107 ∧ SigningImages v.mem ∧ ConstructorView m v.mem flags i ∧
      TxFixture.BodyAt v.mem (window 0 + 8) i tx.body ∧ Core.Heap.Preserved live old 296 m v.mem

/-- The real mode test compares the selected input index with the
original output count. Every missing-output SINGLE allocation reply
returns the specified digest in the caller's measured slice. -/
theorem signingBranch (caller : ConstructorCaller m tx.body i input sig
    (Script.payToPubKeyHashScript hash) segments)
    (entry : LegacyHashAt m tx.body i hash signature.data method j t u)
    (view : ConstructorView m u.mem flags i) :
    SigningBranch m flags tx i hash signature method u := by
  obtain ⟨v, cut⟩ := entry.select caller.loader.bounds caller.loader.valid
  have fit := caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have image := installed caller.loader.valid fit caller.loader.sigSmall caller.loader.pkSmall
    caller.installed
  have helpers := (signingCode image.2.1 (signingInstalledIn image.1)).after
    (entry.kept.trans cut.kept)
  have fields := signingFields cut view
  unfold SigningBranch
  split
  next missing =>
    rw [ite_eq_left missing] at cut
    obtain ⟨a, request⟩ := cut.request entry helpers
    refine ⟨v, a, cut, request, ?_⟩
    intro scratch
    obtain ⟨b, answer⟩ := request.grant cut entry scratch
    obtain ⟨c, returned⟩ := answer.returned request cut entry
    have seen := singleFields returned answer request fields
    have kept := entry.kept.trans (singleRetains returned answer request cut)
    refine ⟨b, c, answer, returned, ?_, seen, caller.embedded seen (transactionKept kept), kept⟩
    rw [Script.Sighash.legacy_single_bug _ _ missing.1 missing.2]
    exact returned.bytes
  next regular =>
    rw [ite_eq_right regular] at cut
    have kept := entry.kept.trans cut.kept
    exact ⟨v, cut, helpers, fields, caller.embedded fields (transactionKept kept), kept⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
