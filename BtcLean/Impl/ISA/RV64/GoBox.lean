import BtcLean.Impl.ISA.RV64.GoBoxReply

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

/-- The library serves every conversion of a script error for which there is
room. -/
structure Boxes (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call from the stack may be made. -/
  ready : ∀ s, BoxCall p s → H.floor ≤ (s.regs 2).toNat → H.charge 24 ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, BoxCall p s → H.floor ≤ (s.regs 2).toNat → H.charge 24 ≤ H.room s.mem →
    ∃ t, lib.reply s t
  /-- Every reply returns a fresh copy. -/
  effect : ∀ s t, BoxCall p s → H.floor ≤ (s.regs 2).toNat → lib.reply s t →
    t.pc = s.regs 1 ∧ BoxReply p H s t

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
    (high : H.floor ≤ (s.regs 2).toNat) (room : H.charge 24 ≤ H.room s.mem)
    (next : ∀ t, t.pc = s.regs 1 → BoxReply p H s t → Served p lib post t) :
    Served p lib post s :=
  .call (boxes.ready s call high room) (boxes.some s call high room) fun t reply =>
    next t (boxes.effect s t call high reply).1 (boxes.effect s t call high reply).2

end BtcLean.Impl.ISA.RV64
