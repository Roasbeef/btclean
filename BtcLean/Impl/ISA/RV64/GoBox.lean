import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The Go conversion of a script error called from RV64 code

  btcd returns a script error as a Go interface value. It builds the error on
  its stack and calls runtime.convT, which copies the three words to a new heap
  object. The instructions of the runtime stay outside the proof, and this
  module states what they do.

  Checked claims:
  * The contract names the copied bytes, the new object and every byte that
    must stay the same.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of the conversion of one script error. -/
structure BoxCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64ConvTBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The type is the linked descriptor of a script error. -/
  type : s.regs 10 = btcdRV64ScriptErrorTypeBase ∧
    Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType.size
  /-- The three words of the error can be read. -/
  value : (s.regs 11).toNat % 8 = 0 ∧ Span p.readable (s.regs 11) 24

/-- The state after the conversion returns. -/
structure BoxReply (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The object is aligned and can be read. -/
  read : (t.regs 10).toNat % 8 = 0 ∧ Span p.readable (t.regs 10) 24
  /-- The object was free. -/
  fresh : ∀ i, i < 24 → ¬H.live s.mem (t.regs 10 + word i)
  /-- The object is now in use. -/
  live : ∀ i, i < 24 → H.live t.mem (t.regs 10 + word i)
  /-- It holds a copy of the error. -/
  copied : ∀ i, i < 24 → t.mem (t.regs 10 + word i) = s.mem (s.regs 11 + word i)
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge 24) s.mem t.mem
  /-- Bytes in use outside the records, the unused stack and the two argument
  slots are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → 16 ≤ (x - (s.regs 2 + 8)).toNat → t.mem x = s.mem x

/-- The library serves every conversion of a script error for which there is
room. -/
structure Boxes (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, BoxCall p s → H.charge 24 ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, BoxCall p s → H.charge 24 ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns a fresh copy. -/
  effect : ∀ s t, BoxCall p s → lib.reply s t → t.pc = s.regs 1 ∧ BoxReply p H s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

/-- A read of copied bytes gives the value of the original. -/
theorem read_copied {m heap : Memory} {dst src : Word} {size off n : Nat}
    (copied : ∀ i, i < size → heap (dst + word i) = m (src + word i)) (fits : off + n ≤ size) :
    readLE heap (dst + word off) n = readLE m (src + word off) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := copied (off + n) (by omega)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at eq
    rw [readLE, readLE, ih (by omega)]
    exact congrArg (fun b : BitVec 8 => _ ||| (b.zeroExtend 64 <<< (8 * n))) eq

/-- A run at the entry of the conversion continues from every return. -/
theorem Boxes.enter (boxes : Boxes p lib H) (call : BoxCall p s)
    (room : H.charge 24 ≤ H.room s.mem)
    (next : ∀ t, t.pc = s.regs 1 → BoxReply p H s t → Served p lib post t) :
    Served p lib post s :=
  .call (boxes.ready s call room) (boxes.some s call room) fun t reply =>
    next t (boxes.effect s t call reply).1 (boxes.effect s t call reply).2

end BtcLean.Impl.ISA.RV64
