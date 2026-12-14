import BtcLean.Impl.ISA.X86.VerifyStackView
import BtcLean.Impl.ISA.X86.VerifyTruth

/-!
  # Testing the last occupied x86-64 vector

  The verifier reads the last slot relative to the end of the
  occupied prefix. Spare capacity does not change the selected
  payload or the checked byte scan.

  Checked claims:
  * The two loads select the beginning and end of the last payload.
  * The checked branch agrees with castToBool on that payload.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {items rest : Items} {bytes : List UInt8} {f : Flags}
  {remaining : Word → Prop} {low code err witness : Word}

/-- The last header begins 24 bytes before the occupied end. Its
two readable pointers delimit exactly the final payload. -/
theorem MainStack.last (h : MainStack p live m sp array capacity (items ++ [(ptr, bytes)])) :
    let last := stackEnd array (items ++ [(ptr, bytes)])
    array ≠ last ∧ UserSpan p.readable (last + -24) 8 ∧
      UserSpan p.readable (last + -16) 8 ∧
      readLE m (last + -24) 8 = ptr ∧ readLE m (last + -16) 8 = ptr + word bytes.length ∧
      Output.Holds m (array + word (24 * items.length)) ptr (ptr + word bytes.length) bytes := by
  have length : (items ++ [(ptr, bytes)]).length = items.length + 1 := by simp
  have fits := h.fits
  rw [length] at fits
  have room := h.storage.2.2.2.2.2.1
  have last := h.storage.1 items.length (by omega)
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at last
  change Output.Holds m (array + word (24 * items.length)) ptr
    (ptr + word bytes.length) bytes at last
  have pos : stackEnd array (items ++ [(ptr, bytes)]) =
      array + word (24 * items.length) + 24 := by
    rw [stackEnd, length, Nat.mul_succ, word, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have start : stackEnd array (items ++ [(ptr, bytes)]) + -24 =
      array + word (24 * items.length) := by rw [pos, BitVec.add_assoc]; simp
  have endAt : stackEnd array (items ++ [(ptr, bytes)]) + -16 =
      array + word (24 * items.length) + 8 := by rw [pos, BitVec.add_assoc]; rfl
  have read : UserSpan p.readable array (24 * capacity) := h.storage.2.2.1.2.1
  have slot := read.field (24 * items.length) 24 (by omega)
  dsimp only
  rw [start, endAt]
  refine ⟨?_, by simpa using slot.field 0 8 (by decide), Spend.xSlot slot (by decide),
    last.1.1, last.1.2.1, last⟩
  intro equal
  have eq := congrArg BitVec.toNat equal
  have bound : 24 * (items.length + 1) < 2 ^ 64 := by omega
  have fit : array.toNat + 24 * (items.length + 1) < 2 ^ 64 := by omega
  rw [stackEnd, length, BitVec.toNat_add, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt fit] at eq
  omega

/-- The verifier's success continuation scans precisely the last
payload and selects the branch given by castToBool. -/
theorem MainStack.test (h : MainStack p live m sp array capacity (items ++ [(ptr, bytes)]))
    (mapped : Mapped base truthCode m)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (top : r 4 = sp + 1856) (bp : r 5 = sp + 2624)
    (status : r 15 = err) (ok : r 0 = 1)
    (bound : bytes.length ≤ 520) (ex : UserSpan p.executable base truthCode.size) :
    CheckedArrives p ⟨base + 523, r, f, m, fs⟩ (TopChoice base sp fs err array
      (stackEnd array (items ++ [(ptr, bytes)])) m (Script.castToBool bytes)) := by
  obtain ⟨ne, lo, hi, start, finish, payload⟩ := h.last
  have endAt := h.header.2.1
  rw [BitVec.add_assoc] at endAt
  have data := h.storage.2.1.fresh (ptr := ptr) (bytes := bytes) (by simp)
  have view : ScriptRange m ptr (ptr + word bytes.length) bytes := by
    refine ⟨?_, by omega, payload.2⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show bytes.length < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt data.2.2.2.1
  exact topItem mapped read write top bp status ok h.header.1 endAt ne lo hi start finish
    view data.1.2.1 ex

end BtcLean.Impl.ISA.X86.Verify
