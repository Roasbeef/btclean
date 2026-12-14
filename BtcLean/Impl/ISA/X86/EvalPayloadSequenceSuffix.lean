import BtcLean.Impl.ISA.X86.EvalPayloadSequencePoint

/-!
  # Tracking unconsumed script bytes on x86-64

  A successful read advances by the encoded size including the push
  opcode and length field. The remaining suffix fits the original
  permission range even when the payload is shorter than the reader.

  Checked claims:
  * Dropping the token advances the cursor and retains the same end.
  * A nonempty suffix supplies the next reader's complete access proof.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

/-- The cursor denotes an exact remaining suffix of the original prevector. -/
def Suffix (data : Word) (bytes : List UInt8) (cursor : Word) (rest : List UInt8) : Prop :=
  ∃ i, cursor = data + word i ∧ i + rest.length = bytes.length ∧ rest = bytes.drop i

/-- A parsed token advances the byte pointer by its complete encoded size. -/
theorem Suffix.drop (h : Suffix data bytes cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest)) :
    Suffix data bytes (cursor + word token.byteSize) rest := by
  obtain ⟨i, rfl, length, suffix⟩ := h
  obtain ⟨_, _, tailAt, size⟩ := Script.Token.read_consumes parse
  refine ⟨i + token.byteSize, ?_, by omega, ?_⟩
  · rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  rw [tailAt, suffix, List.drop_drop]

/-- The retained script, interpreter and reader images provide every
access and separation proof needed for the remaining suffix. -/
theorem Suffix.ready
    (h : Suffix data bytes cursor (op :: tail))
    (frame : Frame p live r m low sp fs err ret stop out)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (env : Inputs p live m r base sp low fs err canary data bytes.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32) :
    EndAt out (r 6) stop ∧ ScriptRange out cursor stop (op :: tail) ∧
      Inputs p live out r base sp low fs err canary cursor (op :: tail).length ∧
      Reader p out base sp fs cursor (op :: tail).length ∧
      DisjointRead sp 1848 cursor (op :: tail).length := by
  obtain ⟨i, rfl, length, suffix⟩ := h
  obtain ⟨last, view⟩ := frame.script prog env object
  have old := prog.reader
  have fits := length.le
  refine ⟨last, ?_, frame.inputs prog env fits,
    ⟨frame.mapped old.code old.exec env.reader, old.exec, old.safe,
      ⟨old.script.1.field _ _ fits, old.script.2.1.field _ _ fits, old.script.2.2.field _ _ fits⟩,
      env.readable.field _ 1 (by simp only [List.length_cons] at length; omega),
      old.read, old.write, old.key⟩, prog.script.1.field _ _ fits⟩
  rw [suffix]
  exact view.drop (by omega)

/-- With no bytes left, the cursor equals the prevector's end. -/
theorem Suffix.done (h : Suffix data bytes cursor [])
    (view : ScriptRange m data stop bytes) : cursor = stop := by
  obtain ⟨i, rfl, length, suffix⟩ := h
  have empty := view.drop (k := i) (by omega)
  rw [← suffix] at empty
  exact (empty.empty.mpr rfl).symm

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
