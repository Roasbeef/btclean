import BtcLean.Impl.ISA.X86.EngineWitnessCloneProgress

/-!
  # The fourth typed response from the completed input loop

  Checked claims:
  * The exhausted index selects the original output count for the
    final call, and the modeled response grants exactly that array.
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

variable {w : State} {space : TxCopy.Buffers permissions body}

/-- The new output allocation follows the actual final input test. -/
structure CloneOutputs (body : TxBody) (space : TxCopy.Buffers permissions body)
    (scratch : Memory) (z u v : State) : Prop where
  /-- The request needs only the original stack and transaction. -/
  trace : CheckedTrace permissions z u
  /-- The caller retains the original segment. -/
  tls : u.fsBase = z.fsBase
  /-- The measured count and return address are the only writes. -/
  mem : u.mem = storeLE 8 (storeLE 8 z.mem (cloneSP + 32) (word body.outputs.val.length))
      cloneSP (btcdAMD64ShallowCopyTxBase + 598)
  /-- The fourth grant retains all earlier permissions. -/
  rows : CloneReply .outputs body.outputs.val.length space.outputs scratch u v

/-- The length and call link occupy only the low 40 bytes of the frame. -/
theorem cloneOutputs_frame (m : Memory) (n : Nat) :
    Framed m (storeLE 8 (storeLE 8 m (cloneSP + 32) (word n))
      cloneSP (btcdAMD64ShallowCopyTxBase + 598)) cloneSP 40 := by
  intro x k gap
  have link : DisjointRead cloneSP 8 x k := by simpa using gap.storeField 0 8 (by decide)
  rw [link.read_store]
  exact (gap.storeField 32 8 (by decide)).read_store ..

/-- The final index reaches the fourth request with the actual
output count and the 32-byte type, even when there are no outputs. -/
theorem CloneInput.outputs (entry : CloneAt body i method ptr code t a)
    (sizes : CloneTypes a.mem) (start : CloneRequest body a b)
    (done : CloneInput body i a b body.inputs.val.length z) (scratch : Memory) :
    ∃ u v, CloneOutputs body entry.space scratch z u v := by
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept done.kept)
  have count : readLE z.mem (z.regs 2 + 40) 8 = word body.outputs.val.length := by
    rw [done.origin.1, start.original done.kept (by decide) (by decide), ← entry.call.arg]
    have k := entry.tx.outs.2.1
    rw [BitVec.add_assoc] at k
    exact k
  obtain ⟨top, bp, gor, _, low, high⟩ := done.caller
  obtain ⟨_, u, path, pc, sp, old, g, tls, lo, hi, kind, len, cap, mem⟩ :=
    cloneAfter (r := z.regs) (f := z.flags) (fs := z.fsBase)
      image ex (writable (by decide) (by decide))
      (by rw [done.origin.1]; exact readable (by decide)) top
      (done.cursor.trans done.counts.1.symm)
  rw [← done.pc] at path
  rw [count] at len cap mem
  have keep : CloneFrame z.mem u.mem := by
    apply CloneFrame.stack
    rw [mem]
    intro x k gap
    exact cloneOutputs_frame _ _ _ _ (by simpa using gap.storeField 0 40 (by decide))
  have frame := done.kept.trans keep
  have ask : CloneAsk .outputs body.outputs.val.length u :=
    ⟨pc, ⟨sp, old.trans bp, g.trans gor, lo.trans low, hi.trans high⟩, ⟨kind, len, cap⟩,
      by rw [mem, readLE_store64]; rfl, entry.alloc.after (start.kept frame)⟩
  obtain ⟨v, reply⟩ := answerClone ask (CloneInput.prior entry.space) entry.space.outputs
    entry.tx.limits.outputs (sizes.after (start.kept frame)) (start.guard entry frame) scratch
  exact ⟨u, v, path, tls, mem, reply⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
