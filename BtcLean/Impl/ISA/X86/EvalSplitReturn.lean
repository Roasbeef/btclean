import BtcLean.Impl.ISA.X86.EvalSplitRuntime

/-!
  # The x86-64 locking interpreter returns with the enlarged stack

  Execute a one-token locking script on a full nonempty stack.
  The linked expansion moves the old headers, copies the new
  payload and releases the old array. EvalScript then destroys
  its own reader and retires the return instruction.

  Checked claims:
  * The stack retains every earlier item with the new payload last.
  * The capacity doubles, and the reader release uses this script's
    payload length independently of all earlier payload lengths.
  * The actual interpreter RET restores the caller and returns true.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open StackItems (Items Owned withItems)
open Sequence (Point Frame Stack occupied protect inserting)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs err ret canary fn old ptr buf data stop fresh cursor : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes rest program : List UInt8} {token : Script.Token}
  {items : Items} {cap count k n : Nat}

/-- With a full nonempty stack below the depth limit, one complete
nonempty push returns success with exactly the previous items and
the supplied payload in a doubled array. -/
theorem returns_full
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop
      (op :: tail))
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary data
      (op :: tail).length)
    (prior : Prior p live m r low err old items.length items)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (limit : items.length < 1000)
    (runtime : Runtime p live response bias fn sp low fs err ret data stop old items r f m token) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ fresh ptr back,
      Calls p live response bias fn sp low fs (r 7) old items fresh ptr token.data
        ⟨base, r, f, m, fs⟩ back ∧
      Returns p back (Sequence.Success p live r sp low fs err ret fresh (2 * items.length)
        (items ++ [(ptr, token.data)]) m) := by
  obtain ⟨buf, s, heap, first, point, yes, opcode, exit⟩ :=
    read prog env prior small off parse pos runtime.reader
  have next : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data (op :: tail).length := by
    simpa [word] using point.frame.inputs prog env
      (show 0 + (op :: tail).length ≤ (op :: tail).length by omega)
  obtain ⟨array, address, t, last, added, check, done⟩ :=
    grow point prog next parse yes opcode limit ⟨pos, size, le_rfl⟩ (runtime.grow _ _ first point)
  have run : Added p live response bias fn sp low fs (r 7) old items buf array address
      token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ last :=
    ⟨s, t, first, added, check, done.site⟩
  have endAt : data + word token.byteSize = stop := by
    have length := (Script.Token.read_consumes parse).2.2.2
    rw [List.length_nil, Nat.add_zero] at length
    rw [length, ← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨buffer, scratch⟩ := done.storage.free env.copy.frame
  obtain ⟨back, release, success⟩ :=
    Sequence.finish env prog.ready.text exit done.frame done.storage done.head done.reader.1
      done.site done.tls done.regs (done.iter.trans endAt)
      (runtime.release _ _ _ _ run buffer scratch)
  exact ⟨array, address, back, ⟨buf, last, run, release⟩, success⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Split
