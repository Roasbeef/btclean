import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputFrame

/-!
  # Entering the linked RV64 output writer

  Read the linked process guard cell and copy the exact caller
  amount before invoking the first SHA write. Retain the script
  object, receiver and outer cursor in the argument frame.

  Checked claims:
  * The transaction image includes the executable output helper.
  * The first write receives the eight-byte stack copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {entry : State} {p : Word} {x : TxOut}
open BtcLean.Serialize


variable [supplied : Core.CallerMemory (BitVec 64)] in
/-- The transaction caller supplies the original executable output writer. -/
theorem outputText (image : ScriptImage script m) (size : script.length ≤ 10000) :
    Text.Mapped coreRV64OutputWriterBase coreRV64OutputWriter m ∧
      TextAccess permissions coreRV64OutputWriterBase coreRV64OutputWriter.size :=
  ⟨image.mapped size (imageIndex coreRV64OutputWriterBase) rfl (by decide +kernel),
    executable .outputWriter (by decide +kernel)⟩

private theorem stable {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

/-- The linked prologue saves its caller and guard, keeps the
script object in x8 and submits the copied amount through x11. -/
theorem outputStart
    (mapped : Text.Mapped coreRV64OutputWriterBase coreRV64OutputWriter m)
    (ex : TextAccess permissions coreRV64OutputWriterBase coreRV64OutputWriter.size)
    (top : r 2 = hashFrame) (ctx : r 10 = context)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64OutputWriterBase, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64OutputWriterBase + 42 ∧
      t.regs 2 = outputFrame ∧ t.regs 8 = r 12 ∧ t.regs 9 = context ∧
      t.regs 10 = context ∧ t.regs 11 = outputFrame ∧ t.regs 12 = 8 ∧
      t.regs 18 = 0x6028 ∧ CountHeld r t.regs ∧ t.mem = outputSave m r) := by
  change readLE m (coreRV64OutputWriterBase + (7036932#64 + -30)) 8 = _ at cell
  rv_window mapped ex
  rv_stores mapped ex as first with [top]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
  rv_stores first ex as saved with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores saved ex as locals with []
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ctx, ctx, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [stable]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
