import BtcLean.Impl.ISA.RV64.ExecuteCloneJump
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneEntry

/-!
  # The first actual transaction-copy allocation request

  Checked claims:
  * Both pointer counts equal the original number of inputs.
  * The machine reaches the linked allocator via the real trampoline
    before any extra permission has been granted.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- The copy helper reserves 232 bytes below the signing frame. -/
def cloneSP : Word := signingSP - 232

/-- The copy prologue and allocation call reach makeslice under the
initial permissions and use exactly the pre-existing stack. -/
structure CloneReserve (n : Nat) (c a : State) : Prop where
  /-- All intervening instructions were checked. -/
  trace : CheckedTrace permissions c a
  /-- The first request reserves one pointer for each input. -/
  request : CloneRequest (p := permissions) cloneSP 90 0x4c1240 n a
  /-- The stored count follows the local clear and the two saves. -/
  mem : a.mem = storeLE 8 (cloneSaved c.mem cloneSP c.regs) (cloneSP + 64) (word n)

/-- The first allocation request has touched only the stack. -/
theorem CloneReserve.frame {n : Nat} (start : CloneReserve n c a) :
    Framed c.mem a.mem cloneSP 248 := by
  rw [start.mem]
  exact Framed.write (by decide) cloneSaved_frame

/-- The first allocator entry has the input count of the original
transaction as both length and capacity, with its exact type argument. -/
theorem CloneAt.reserve (entry : CloneAt body i method ptr code t c) :
    ∃ a, CloneReserve body.inputs.val.length c a := by
  have safe : DisjointRead cloneSP 248 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have write : Span permissions.writable cloneSP 248 := writable (by decide) (by decide)
  obtain ⟨u, trace, pc, top, g, tx, mem⟩ :=
    cloneStart (r := c.regs) entry.clone.1 entry.clone.2.1 safe write (by decide)
      (entry.call.caller.1.trans (by decide))
      (by rw [entry.call.caller.2, entry.guard, entry.call.caller.1]; decide)
      (by rw [entry.call.caller.2]; exact ⟨by decide, readable (by decide)⟩)
  rw [← entry.call.pc] at trace
  have frame : Framed c.mem u.mem cloneSP 248 := by rw [mem]; exact cloneSaved_frame
  have keep : Core.Heap.Preserved live old 296 c.mem u.mem :=
    fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  have n : readLE u.mem (u.regs 10 + 16) 8 = word body.inputs.val.length := by
    rw [tx, frame]
    · have len := entry.tx.ins.2.1
      rw [BitVec.add_assoc] at len
      exact len
    rw [entry.call.arg]
    exact separate (by decide) (by decide) (by decide)
  have image := entry.clone.after keep
  obtain ⟨v, call, target, back, stack, thread, kind, len, cap, stored⟩ :=
    cloneReserve (r := u.regs) image.1 image.2.1 safe write (by decide) top
      (by rw [tx, entry.call.arg]; exact ⟨by decide, readable (by decide)⟩)
  rw [← pc] at call
  rw [n] at len cap stored
  have saved : Framed c.mem v.mem cloneSP 248 := by
    rw [stored]
    exact Framed.write (by decide) frame
  have setup := entry.stack.after (fun _ _ held gap =>
    saved _ _ (outside (by decide) (by decide) held gap))
  obtain ⟨a, linked, ask, same⟩ := cloneJump (r := v.regs) setup back stack
    (thread.trans (g.trans entry.call.caller.2)) kind len cap
  rw [← target] at linked
  exact ⟨a, trace.trans (call.trans linked), ask, by rw [same, stored, mem]⟩

/-- The allocated length, original transaction pointer and caller
link are saved before the allocator handles the request. -/
theorem CloneReserve.saved (start : CloneReserve body.inputs.val.length c a)
    (entry : CloneAt body i method ptr code t c) :
    readLE a.mem (cloneSP + 64) 8 = word body.inputs.val.length ∧
    readLE a.mem (cloneSP + 240) 8 = window 0 + 8 ∧
    readLE a.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136 := by
  rw [start.mem, cloneSaved]
  refine ⟨Scan.read_eight .., ?_, ?_⟩
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, entry.call.arg]
  iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  rw [show cloneSP + 0 = cloneSP by decide]
  exact (Scan.read_eight ..).trans entry.call.link

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
