import BtcLean.Impl.ISA.RV64.ScriptHashTurn

/-!
  # The code that Step runs between the scripts of a P2SH spend on RV64

  Checked claims:
  * Steps that keep the inputs keep this code and its constants.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m heap : Memory}
  {g : Word}

/-- The linked functions, the type of a byte slice and the write barrier flag
are inputs. -/
structure Tools (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- Step. -/
  step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep)
  /-- CheckErrorCondition. -/
  check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition)
  /-- PopBool. -/
  pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool)
  /-- nipN. -/
  nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN)
  /-- checkScriptParses. -/
  parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses)
  /-- The tokenizer's Next. -/
  token : Linked p I m (btcdRV64NextBase, btcdRV64Next)
  /-- The jump to growslice. -/
  growJump : Linked p I m (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline)
  /-- growslice. -/
  grow : Linked p I m (btcdRV64GrowSliceBase, btcdRV64GrowSlice)
  /-- The jump to makeslice. -/
  makeJump : Linked p I m (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
  /-- makeslice. -/
  make : Linked p I m (btcdRV64MakeSliceBase, btcdRV64MakeSlice)
  /-- getStack. -/
  get : Linked p I m (btcdRV64GetStackBase, btcdRV64GetStack)
  /-- setStack. -/
  set : Linked p I m (btcdRV64SetStackBase, btcdRV64SetStack)
  /-- DropN. -/
  drop : Linked p I m (btcdRV64DropNBase, btcdRV64DropN)
  /-- The jump to convT. -/
  boxJump : Linked p I m (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline)
  /-- convT. -/
  box : Linked p I m (btcdRV64ConvTBase, btcdRV64ConvT)
  /-- The type of a script error. -/
  error : Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
    Span I btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size ∧
    Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType m
  /-- The type of a byte slice. -/
  desc : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
    Span I btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
    Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m
  /-- The write barrier is off. -/
  barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
    readLE m btcdRV64Barrier 4 = 0

/-- A later memory with the same inputs, and more inputs. -/
theorem Tools.after (h : Tools p I m) (f : GoFrame p H a g I m heap) (wide : ∀ x, I x → J x) :
    Tools p J heap := by
  have now {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Linked p J heap t :=
    ⟨l.1, l.2.1.mono wide, l.now f⟩
  exact ⟨now h.step, now h.check, now h.pop, now h.nip, now h.parser, now h.token, now h.growJump,
    now h.grow, now h.makeJump, now h.make, now h.get, now h.set, now h.drop,
    now h.boxJump, now h.box, ⟨h.error.1, h.error.2.1.mono wide, f.mapped h.error.2.1 h.error.2.2⟩,
    ⟨h.desc.1, h.desc.2.1.mono wide, f.mapped h.desc.2.1 h.desc.2.2⟩,
    ⟨h.barrier.1.mono wide, h.barrier.2.1, (f.read h.barrier.1).trans h.barrier.2.2⟩⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
