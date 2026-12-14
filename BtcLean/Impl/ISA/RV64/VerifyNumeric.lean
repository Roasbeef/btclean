import BtcLean.Impl.ISA.RV64.VerifySuffix

/-!
  # The RV64 numeric push helpers at verifier entry

  The numeric interpreter path writes a one-byte encoding and
  allocates one stack element. Both helpers use the same guard cell
  as the verifier. The prefix changes neither their code nor constants.

  Checked claims:
  * The guard cell and operator new targets coincide for both calls.
  * The verifier prefix preserves the inputs of both numeric helpers.
  * Either interpreter can use the empty main vector for its first push.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (Positive Stable LiveExit arguments serializerLive SeparateData)

set_option maxRecDepth 65536

variable {m heap : Memory} {p : Permissions} {r regs : Nat → Word} {s : State}
  {base eval sp low guard canary err a : Word} {n k : Nat}
  {live : Word → Prop}

/-- The numeric serializer and stack insertion routine resolve the
same guard cell and allocation symbol at any load bias. -/
theorem numericTargets (eval : Word) :
    eval + 1318 + -0x732 + 0x6bbc54#64 = eval + 0x6bba48#64 ∧
    eval + 1318 + -0x1a28 + 0x6bcf4a#64 = eval + 0x6bba48#64 ∧
    eval + 1318 + -0x732 + 0x20f8ca = eval + 1318 + -0x1a28 + 0x210bc0 := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

private theorem preservedImage {image : Array (BitVec 8)}
    (old : Heap.Image live low k m a image) (keep : Preserved sp err m heap)
    (safe : Outside sp err a image.size) : Heap.Image live low k heap a image :=
  ⟨old.span, old.apart, keep.mapped safe old.mapped⟩

/-- The verifier's entry memory supplies these two helper interfaces,
constant ranges and live bytes. The helper calls replace the incoming
link, stack, destination and source with their interpreter values. -/
structure Numeric (p : Permissions) (live : Word → Prop) (m : Memory)
    (eval sp low guard canary : Word) (r : Nat → Word) (n : Nat) : Prop where
  /-- The active interpreter frame, status and executable bytes remain live. -/
  reserved : LiveExit live eval (child sp) (sp + 56) (r 15)
  /-- The dispatch offsets are mapped at the interpreter load bias. -/
  table : Text.Mapped (eval + 1318 + 0x365c6e#64) coreRV64EvalDispatch m
  /-- The jump table does not overlap the preceding writes. -/
  tableSafe : Outside sp (r 15) (eval + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- The reader also leaves the jump table intact. -/
  readerSafe : DisjointRead (child sp + -112) 112 (eval + 1318 + 0x365c6e#64)
    coreRV64EvalDispatch.size
  /-- The selected four-byte offset is readable. -/
  read : DataAccess p.readable
    (eval + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * (n + 1))) 4
  /-- The helper that produces the byte has a 144-byte private stack. -/
  number : Number.Inputs p (serializerLive live low) m
    (arguments (put r 2 (child sp)) (eval + 1318 + 114) (child sp + 360) (BitVec.ofNat 64 n))
    (eval + 1318 + -0x732) low guard canary
  /-- The caller protects the insertion operands through serialization. -/
  stable : Stable live (eval + 1318) low (child sp + 360) (sp + 56) guard
  /-- The insertion helper takes the encoded byte vector and the main stack. -/
  move : StackMove.Inputs p live m
    (arguments (put r 2 (child sp)) (eval + 1318 + 122) (sp + 56) (child sp + 360))
    (eval + 1318 + -0x1a28) (low + 32) guard canary
  /-- The serializer's executable bytes are outside the preceding writes. -/
  numberSafe : Outside sp (r 15) (eval + 1318 + -0x732) coreRV64ScriptNum.size
  /-- The insertion helper's executable bytes are outside the preceding writes. -/
  moveSafe : Outside sp (r 15) (eval + 1318 + -0x1a28) coreRV64StackMove.size
  /-- Both calls use the same operator new symbol. -/
  allocSafe : Outside sp (r 15) (eval + 1318 + -0x1a28 + 0x210bc0) coreRV64OperatorNew.size
  /-- The inverse of three remains outside the preceding writes. -/
  inv : Outside sp (r 15) (eval + 1318 + -0x1a28 + 0x2ac97a#64) coreRV64InverseThree.size
  /-- The element count limit remains outside the preceding writes. -/
  maximum : Outside sp (r 15) (eval + 1318 + -0x1a28 + 0x2af80a#64) coreRV64VectorMax.size

/-- The serializer has the same code, guard and stack permissions
with the interpreter's actual register file at its call site. -/
theorem Numeric.serializer (h : Numeric p live m eval sp low guard canary r n)
    (env : Environment p m eval sp (r 15) guard canary) (keep : Preserved sp (r 15) m heap) :
    Number.Inputs p (serializerLive live low) heap
      (arguments (put regs 2 (child sp)) (eval + 1318 + 114) (child sp + 360)
        (BitVec.ofNat 64 n)) (eval + 1318 + -0x732) low guard canary := by
  have old := h.number
  have cur := env.after keep
  have cell := cur.ptr.2.1
  have alloc := h.allocSafe
  obtain ⟨target, _, shared⟩ := numericTargets eval
  rw [← target] at cell
  rw [← shared] at alloc
  exact ⟨preservedImage old.code keep h.numberSafe, preservedImage old.alloc keep alloc,
    old.exec, old.entry, old.stack, old.aligned, old.link, old.frame, old.read, old.write,
    ⟨old.cell.1, cell, old.cell.2.2⟩,
    ⟨old.key.1, old.key.2.1, cur.value.2.1, old.key.2.2.2⟩, old.output⟩

/-- The insertion helper sees its original code, size constants and
guard. Only the link, stack and two vector arguments matter at entry. -/
theorem Numeric.insertion (h : Numeric p live m eval sp low guard canary r n)
    (env : Environment p m eval sp (r 15) guard canary) (keep : Preserved sp (r 15) m heap) :
    StackMove.Inputs p live heap
      (arguments (put regs 2 (child sp)) (eval + 1318 + 122) (sp + 56) (child sp + 360))
      (eval + 1318 + -0x1a28) (low + 32) guard canary := by
  have old := h.move
  have cur := env.after keep
  have cell := cur.ptr.2.1
  rw [← (numericTargets eval).2.1] at cell
  exact ⟨preservedImage old.code keep h.moveSafe, preservedImage old.alloc keep h.allocSafe,
    old.exec, old.entry, old.stack, old.aligned, old.link, old.frame, old.read, old.write,
    ⟨old.cell.1, cell, old.cell.2.2⟩,
    ⟨keep.mapped h.inv old.inv.1, old.inv.2⟩, ⟨keep.mapped h.maximum old.maximum.1, old.maximum.2⟩,
    old.stackVec, old.source, old.key.1, old.key.2.1, cur.value.2.1, old.key.2.2.2⟩

private theorem mainOutside (env : Environment p m eval sp (r 15) guard canary)
    (fields : Fields sp (r 15) regs) :
    Eval.Outside regs (sp + 56) 24 := by
  unfold Eval.Outside
  obtain ⟨data, status⟩ := fields
  rw [status]
  refine ⟨?_, ?_, fun nz => (env.status nz).2.1.field 56 24 (by decide)⟩ <;>
    rcases data with eq | eq <;> rw [eq, BitVec.add_assoc] <;>
      exact DisjointRead.atOffsets _ (by decide)

/-- The initial inputs, actual interpreter arguments and cleared stack
support a numeric push at either interpreter call. -/
theorem Numeric.positiveAt {link script record : Word}
    (h : Numeric p live m eval sp low guard canary r n)
    (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r link script record s)
    (fields : Fields sp (r 15) s.regs) (intact : Intact r sp canary m s.mem) :
    Positive p live s.mem s.regs eval (child sp) low guard canary n := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  obtain ⟨keep, headers, _⟩ := intact
  refine ⟨?_, keep.mapped h.tableSafe h.table, h.read,
    ⟨⟨h.tableSafe.2.1, fields.outside h.tableSafe⟩, h.readerSafe⟩,
    h.serializer env keep, ?_, ?_, ?_, ?_, ⟨h.inv.2.1, fields.outside h.inv⟩,
    ⟨h.maximum.2.1, fields.outside h.maximum⟩⟩
  · rw [dst, status]
    exact h.reserved
  · rw [dst]
    exact h.stable
  · rw [dst]
    exact h.insertion env keep
  · rw [dst, Output.Header, BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨headers.1, headers.2.1, headers.2.2.1⟩
  · rw [dst]
    exact mainOutside env fields

/-- The initial inputs, actual interpreter arguments and cleared stack
establish all preconditions for the positive numeric push. -/
theorem Numeric.positive (h : Numeric p live m eval sp low guard canary r n)
    (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem) :
    Positive p live s.mem s.regs eval (child sp) low guard canary n := by
  have ⟨_, _, _, _, _, _, _, data, status, _⟩ := call
  exact h.positiveAt env call ⟨.inr data, status⟩ intact

end BtcLean.Impl.ISA.RV64.Verify
