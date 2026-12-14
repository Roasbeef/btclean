import BtcLean.Impl.ISA.RV64.VerifyPushReturn
import BtcLean.Impl.ISA.Spend.Payload

/-!
  # The second interpreter call for one RV64 data push

  The verifier starts the locking script with the empty header left
  by the unlocking script. The reader and the stack insertion helper
  reuse the 112 bytes immediately below the interpreter.

  Checked claims:
  * Both calls share the loaded operator new and sized delete entries.
  * The optional bulk copy uses the original loader binding.
  * A parsed nonempty single push cannot match either template.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live remaining : Word → Prop}
  {response : State → Option State} {s : State} {m : Memory}
  {base bias fn sp guard canary data stop low : Word} {k : Nat}
  {op : UInt8} {tail : List UInt8} {token : Script.Token}

/-- The reader and the insertion helper allocate through the same
operator new entry, at every load bias. -/
theorem pushNew (bias : Word) :
    GetOp.newPC (bias + coreRV64EvalScriptBase + 0xa50a) =
      bias + coreRV64StackCopyBase + 0x25ae10 := by
  rw [GetOp.newPC, BitVec.add_assoc]
  change bias + coreRV64GetOpBase - coreRV64GetOpBase + coreRV64OperatorNewBase = _
  rw [BitVec.add_sub_cancel, (StackCopy.addresses bias).2.2]

/-- The existing copy environment supplies the reader with the same
protected stack slots, guard and two linked heap functions. -/
theorem Zero.reader (h : Zero p live remaining m bias sp guard canary r)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (script : Span live data k) (keep : Preserved sp (r 15) m s.mem) :
    Eval.Payload.Inputs p live s.mem (bias + coreRV64EvalScriptBase)
      (child sp) guard data k := by
  refine ⟨h.reserved.frame, h.copy.frame, h.copy.aligned, script, h.copy.key.1, text, ?_, ?_⟩
  · rw [pushNew]
    have gap := h.alloc
    rw [← (StackCopy.addresses bias).2.2] at gap
    exact ⟨h.copy.alloc.span, keep.mapped gap h.copy.alloc.mapped, h.copy.entry⟩
  · rw [Eval.Payload.deleteAt, Eval.Payload.releaseTarget]
    exact ⟨h.release.2.2.2.mono h.subset,
      keep.mapped h.release.2.2.1 h.release.1, h.release.2.1⟩

/-- The resolved memmove stub, jump slot and library response needed
only when the constructor copies more than one byte. -/
def PushLibrary (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp err : Word) (m : Memory) (n : Nat) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Outside sp err (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧ Outside sp err (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (child sp + -112) 112 (bias + coreRV64MemmoveSlot) 8 ∧
    ∀ buf, Heap.Fresh live p.readable p.writable 0 0 buf n →
      ∀ header, StackMove.Allocation (Eval.Payload.withBuffer live buf n) p header →
        Memmove.Runtime p (StackCopy.withHeader (Eval.Payload.withBuffer live buf n) header)
          fn response

/-- The original bulk-copy binding remains valid at either interpreter
entry when the verifier has preserved its slot and instructions. -/
theorem PushLibrary.afterAt (lib : PushLibrary p live response bias fn sp (r 15) m k)
    (fields : Fields sp (r 15) s.regs)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Payload.Library p live response bias fn (child sp) s.regs s.mem k := by
  intro many
  obtain ⟨⟨mapped, exec, read, value, bit⟩, code, gap, slot, safe, away, runtime⟩ := lib many
  exact ⟨⟨keep.mapped gap mapped, exec, read, (keep _ _ safe).trans value, bit⟩,
    code, slot, away, ⟨safe.2.1, fields.outside safe⟩, runtime⟩

/-- The two verifier initializations and first interpreter call preserve
the original bulk-copy binding for the second interpreter call. -/
theorem PushLibrary.after (lib : PushLibrary p live response bias fn sp (r 15) m k)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Payload.Library p live response bias fn (child sp) s.regs s.mem k := by
  obtain ⟨_, _, _, _, _, _, _, data, status, _⟩ := call
  exact lib.afterAt ⟨.inr data, status⟩ keep

/-- Both negative template tests follow from the actual locking script
and its single nonempty token, for either prevector layout. -/
theorem Locking.payload
    (locking : Locking p m base sp (r 15) guard (r 11) data stop (op :: tail))
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data (op :: tail).length)
    (read : Span p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, [])) (pos : 0 < token.data.length) :
    Nonmatching p m (r 11) (Slots (templateLow sp) sp (Protected live sp low (r 15))) := by
  obtain ⟨no, miss⟩ := Spend.pushNoTemplates parse pos
  exact .inr ⟨data, stop, _, locking.storage, locking.view, locking.ptr, read,
    ⟨locking.object.templates, locking.object.clear, object, reach, locking.object⟩,
    ⟨locking.script.templates, locking.script.clear, script, apart, locking.script⟩, no, miss⟩

end BtcLean.Impl.ISA.RV64.Verify
