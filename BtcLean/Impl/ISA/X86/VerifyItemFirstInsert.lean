import BtcLean.Impl.ISA.X86.VerifyItemBuildInput
import BtcLean.Impl.ISA.X86.VerifyUnlockSigFirst
import BtcLean.Impl.ISA.X86.VerifySavedPairFirstInsert

/-!
  # The first measured insertion of the signature push with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The inserted byte agrees with the head of the complete push encoding.
  * The initial object is empty and the caller supplies the actual link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked blank stores force the inline case of CScript storage. -/
theorem ItemBuildInput.emptySize
    (h : ItemBuildInput hash signature key array ptr address s t) :
    readLE t.mem (t.regs 7 + 28) 4 = 0 := by
  rcases h.blank with ⟨size, _⟩ | ⟨_, ext⟩
  · exact size
  obtain ⟨_, _, _, _, builder⟩ := h.path.via
  obtain ⟨_, _, _, store⟩ := builder.stores
  rw [h.path.args.1, store, Eval.CheckSig.atBuilder, Eval.CheckSig.blank] at ext
  iterate 4 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))] at ext
  rw [Scan.read_eight] at ext
  exact False.elim ((by decide : (0 : Word) ≠ helperSP + 80) ext)

/-- Both input pointers, the empty destination and the canary satisfy
the checked operator entry and all three length cases. -/
theorem ItemBuildInput.first
    (h : ItemBuildInput hash signature key array ptr address s t)
    (bound : signature.length ≤ 520) :
    ∃ z, CheckedTrace permissions t z ∧ AtInsert builderSP signature.length t z := by
  obtain ⟨vec, item⟩ := h.operand
  exact Eval.Signature.enter (data := ptr) (sp := builderSP) h.image h.exec h.pc h.top
    (writable (by decide) (by decide))
    (writable (by decide) (by decide)) (by simpa using vec.field 0 16 (by decide))
    item.1.1 item.1.2.1 bound (by rw [h.path.tls]; exact readable (by decide))
    (by rw [h.path.args.1]; exact readable (by decide)) h.emptySize
    (by
      rw [h.arg]
      have gap : DisjointRead builderSP 72 array (24 * 4) := h.stack.apart (held (by decide))
      simpa using gap.field 0 16 (by decide))
    (by rw [h.path.tls]; exact separate (by decide) (by decide) (by decide))
    (by rw [h.path.args.1]; exact separate (by decide) (by decide) (by decide))

/-- The first nested insertion with the original matching call and
the actual first byte of the independently encoded signature. -/
structure ItemSignatureInsert (hash signature key : List UInt8) (array ptr address : Word)
    (s t z : State) : Prop where
  /-- The matched interpreter supplied the exact builder entry. -/
  start : ItemBuildInput hash signature key array ptr address s t
  /-- The builder reached this insertion by a checked trace. -/
  run : CheckedTrace permissions t z
  /-- The measured signature determines the arguments and return link. -/
  called : AtInsert builderSP signature.length t z
  /-- The same pin is mapped at the selected local copy. -/
  image : Mapped coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert z.mem
  /-- The original caller script, loader and guard are live. -/
  source : Source hash z.mem
  /-- The stack still owns the two original allocations. -/
  stack : ItemStack permissions live z.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The destination script initially has zero bytes. -/
  empty : readLE z.mem (z.regs 7 + 28) 4 = 0
  /-- The first insertion reads the actual head of the signature encoding. -/
  head : (Script.pushEncoding signature).head? = some (UInt8.ofBitVec (z.mem (z.regs 2)))
  /-- The direction flag is clear. -/
  direction : z.directionFlag = false

/-- The checked frame writes lie below both input scripts. The actual
next call continues at the first insertion with both input vectors. -/
theorem ItemBuildInput.insert
    (h : ItemBuildInput hash signature key array ptr address s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ z, ItemSignatureInsert hash signature key array ptr address s t z := by
  obtain ⟨z, run, call⟩ := h.first bound
  have frame : Scan.Framed t.mem z.mem (builderSP - 8) 80 := by
    intro a n gap
    exact call.kept (gap.storeField 8 72 (by decide)) (fun i hi => le_trans (by decide) (gap i hi))
  have src : Source hash z.mem :=
    h.source.after fun a n external => frame _ _ (external.2.storeField 3792 80 (by decide))
  refine ⟨z, h, run, call, src.insertCode size, src, ?_, ?_, call.value bound, ?_⟩
  · apply h.stack.after
    · apply h.stack.header.after
      intro i hi
      exact frame _ _
        ((separate (by decide) (by decide) (by decide) :
          DisjointRead (builderSP - 8) 80 (sp + 1984#64) 24).field i _ hi)
    intro a n away
    exact frame _ _ (away _ _ (held (by decide)))
  · rw [call.args.1, frame]
    · exact h.emptySize
    rw [h.path.args.1]
    exact separate (by decide) (by decide) (by decide)
  exact run.direction.trans h.direction

/-- The builder calls the mapped insert routine with an empty script,
its start as the insertion point and a readable marker reference. -/
theorem ItemSignatureInsert.arguments
    (h : ItemSignatureInsert hash signature key array ptr address s t z) :
    z.pc = coreAMD64PrevectorInsertBase ∧
      UserSpan permissions.executable coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert.size ∧
      z.regs 7 = helperSP + 80 ∧ z.regs 6 = z.regs 7 ∧
      UserSpan permissions.readable (z.regs 7) 32 ∧
      UserSpan permissions.writable (z.regs 7) 32 ∧
      UserSpan permissions.readable (z.regs 2) 1 ∧
      readLE z.mem (z.regs 4) 8 = coreAMD64BuildSignatureScriptBase +
        continuation signature.length := by
  obtain ⟨first, second, byte⟩ := h.called.args
  have obj := first.trans h.start.path.args.1
  refine ⟨h.called.pc, executable (by decide) (by decide +kernel), obj,
    second.trans first.symm, ?_, ?_, ?_, h.called.link⟩
  · rw [obj]
    exact readable (by decide)
  · rw [obj]
    exact writable (by decide) (by decide)
  rw [byte, markerOffset]
  split_ifs <;> exact readable (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
