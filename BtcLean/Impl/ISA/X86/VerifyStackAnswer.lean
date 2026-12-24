import BtcLean.Impl.ISA.X86.VerifyStackCheckSig
import BtcLean.Impl.ISA.X86.VerifyStackFinished

/-!
  # VerifyScript's answer after a final signature check on x86-64

  This module joins the interpreter's last steps with the verifier's return.
  Its input is the helper's decision on two operands. Its result is the
  verdict and the status that the caller of VerifyScript reads.

  Checked claims:
  * A false decision returns zero with error two.
  * A true decision returns one, or zero with the witness error.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open Core.SequencePool (headers headers_nat)
open KeyHash (flagMemory)
open StackItems (Items withItems withRegion Owned restrictFresh)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized)

variable {flags : Script.Flags} {sig tail signature key : List UInt8} {op : UInt8}
  {token : Script.Token} {items last : Items} {m heap : Memory} {empty ok yes : Bool}
  {s b c t z w out result : State} {array p q code : Word} {capacity next cap : Nat}

/-- From the helper's decision to the return of VerifyScript. -/
structure Answered (flags : Script.Flags) (items : Items) (signature key : List UInt8)
    (p q : Word) (next cap : Nat) (ok empty : Bool) (w result : State) : Prop where
  /-- The decision replaces the operands, the interpreter returns and the
  verifier releases both stacks. -/
  path : ∃ b z out, Popped signature key p q next w b ∧ Decided ok next b z ∧ Exited cap z out ∧
    Finished flags items (headers next) next
      (if ok then [(Core.SequencePool.payload 2, [1])] else [])
      (ok && (!flags.witness || empty)) (pushStatus ok (!flags.witness || empty)) out result

/-- The byte for a true decision on the stack is an owned item. -/
private theorem trueStack (few : next ≤ 2000) (two : 2 ≤ next)
    (slots : DataAllocation live permissions (headers next) (24 * next))
    (head : Core.Output.Header heap (sp + 1984#64) (headers next) (headers next + 24)
      (headers next + word (24 * next)))
    (item : Core.Output.Holds heap (headers next) (Core.SequencePool.payload 2)
      (Core.SequencePool.payload 2 + 1) [1]) :
    MainStack permissions live heap sp (headers next)
      next [(Core.SequencePool.payload 2, [1])] := by
  have place := headers_nat few
  have pool := restrictFresh (more := withItems live []) slots
    (fun _ h => by simpa [withItems] using h)
  have fresh : Heap.Fresh (withRegion (withItems live []) (headers next) (24 * next))
      (GetOp.UserPermit permissions.readable) (GetOp.UserPermit permissions.writable) 0 0
      (Core.SequencePool.payload 2) 1 := by
    apply Core.SequencePool.space access (by decide) (by decide) (by decide)
    intro x lo hi held
    change 0x4000800 ≤ x.toNat at lo
    change x.toNat < 0x4000801 at hi
    rcases held with old | array
    · have old : live x := by simpa [withItems] using old
      change x.toNat < 0x4000000 at old
      omega
    have := (Core.SequencePool.in_headers few array).1
    omega
  obtain ⟨owned, storage⟩ := Owned.nil.appendWithArray (bytes := [1]) (by decide) pool fresh
  refine ⟨by decide, by simpa using (by omega : 1 ≤ next), head, ?_, owned, storage⟩
  intro i hi
  have zero : i = 0 := by simpa using hi
  subst i
  rw [show word (24 * 0) = 0#64 from rfl, BitVec.add_zero]
  exact item

/-- The decision determines the verdict of the whole call. -/
theorem Lock.answer
    (lock : Lock flags (op :: tail) capacity [(p, signature)]
      (flagMemory m empty sig (op :: tail)) s)
    (at' : Handled flags (op :: tail) token capacity [(p, signature)] next s c t)
    (small : (op :: tail).length ≤ 10000) (sized : Sized [(p, signature)])
    (parse : Script.Token.read op tail = some (token, [172]))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (valid : flags.witness = true → flags.p2sh = true) (reply : Reply ok c w) :
    ∃ result, Answered flags [(p, signature)] signature token.data p
      (Core.SequencePool.payload 1) next token.data.length ok empty w result := by
  have few := at'.most
  have place := headers_nat few
  have frame := at'.point.frame
  have stored := at'.point.storage
  have two : 2 ≤ next := stored.fits
  obtain ⟨_, _, _, _, _, dst, _⟩ := lock.call
  have head := at'.point.head
  rw [dst] at head
  have owned := stored.stored.2.1
  have nonnull : p ≠ 0 ∧ Core.SequencePool.payload 1 ≠ 0 :=
    ⟨(owned.fresh (by simp : (p, signature) ∈ _)).1.1, by decide⟩
  have code := (opcodeCode (sig := sig) m empty small).after (heap := w.mem)
    fun a k hi => reply.reads.static lock at' hi
  have pool (i k : Nat) (fit : i + k ≤ 48) :
      readLE w.mem (headers next + BitVec.ofNat 64 i) k =
        readLE c.mem (headers next + BitVec.ofNat 64 i) k := by
    have loc : (headers next + BitVec.ofNat 64 i).toNat = (headers next).toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact reply.reads.above (by omega) (by omega)
  have first : Core.Output.Header w.mem (headers next) p (p + word signature.length)
      (p + word signature.length) := by
    have old := (stored.stored.1 0 (by simp)).1
    rw [show headers next + word (24 * 0) = headers next from BitVec.add_zero _] at old
    exact old.after fun i hi => pool i 8 (by omega)
  have second : Core.Output.Header w.mem (headers next + 24) (Core.SequencePool.payload 1)
      (Core.SequencePool.payload 1 + word token.data.length)
      (Core.SequencePool.payload 1 + word token.data.length) := by
    have old := (stored.stored.1 1 (by simp)).1
    refine Core.Output.Header.after (m := c.mem) old fun i hi => ?_
    rw [BitVec.add_assoc, show (24 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (24 + i) from
      (BitVec.ofNat_add ..).symm]
    exact pool _ 8 (by omega)
  have main : readLE w.mem (sp + 160#64) 8 = sp + 1984#64 :=
    (reply.reads.slot 160#64 8 (by decide) (by decide) (by decide) (by decide)).trans
      (frame.stack.trans dst)
  have header : Core.Output.Header w.mem (sp + 1984#64) (headers next) (headers next + 48)
      (headers next + word (24 * next)) := head.after fun i hi => by
    rw [BitVec.add_assoc]
    have loc : ((1984 : Word) + BitVec.ofNat 64 i).toNat = 1984 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (1984 + i % 2 ^ 64) % 2 ^ 64 = _
      omega
    exact reply.reads.slot _ 8 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨b, popped⟩ := reply.pop code two few nonnull main header first second
  obtain ⟨z, decided⟩ := popped.push reply code two few main
    ((reply.reads.slot 180#64 4 (by decide) (by decide) (by decide) (by decide)).trans at'.code)
  have final : data + word token.byteSize + 1 = data + word (op :: tail).length := by
    have total := (Script.Token.read_consumes parse).2.2.2
    simp only [List.length_cons, List.length_nil] at total ⊢
    rw [BitVec.add_assoc, show (1 : Word) = word 1 from rfl, word, word, word, ← BitVec.ofNat_add]
    congr 2
  obtain ⟨out, exited, restored⟩ :=
    decided.exit popped reply lock at' small final pos size
  have quiet := exited.quiet decided popped reply lock at'
  have home := quiet.home lock small parse pos sized (by simp) exited.pc exited.tls restored
  have slots : DataAllocation live permissions (headers next) (24 * next) :=
    Eval.Payload.freshPrior stored.stored.2.2 fun x old =>
      .inl (moreLive x old)
  have last {x : Word} {n : Nat} (lo : sp.toNat + 1848 ≤ x.toNat) (hi : x.toNat + n ≤ 2 ^ 64) :
      readLE out.mem x n = readLE z.mem x n := by
    have base : sp.toNat + 1848 ≤ 2 ^ 64 := by decide
    have one : (sp - 8).toNat + 8 = sp.toNat := by decide
    have two : (sp + 108#64).toNat + 4 ≤ sp.toNat + 1848 := by decide
    have three : (registers 9).toNat + 4 ≤ sp.toNat := by decide
    exact exited.reads x n hi (separate (by omega) hi (.inl (by omega)))
      (separate (by omega) hi (.inl (by omega))) (separate (by omega) hi (.inl (by omega)))
  have stack : Core.Output.Header out.mem (sp + 1984#64) (headers next) (headers next + 24)
      (headers next + word (24 * next)) := decided.header.after fun i hi => by
    have loc : (sp + 1984#64).toNat = sp.toNat + 1984 := by decide
    have top : sp.toNat + 2640 ≤ 2 ^ 63 := by decide
    have here : (sp + 1984#64 + BitVec.ofNat 64 i).toNat = sp.toNat + 1984 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact last (by omega) (by omega)
  have low : sp.toNat + 1848 ≤ 0x4000000 := by decide
  have item := decided.item
  have slot (i : Nat) (hi : i + 8 ≤ 24) : readLE out.mem (headers next + BitVec.ofNat 64 i) 8 =
      readLE z.mem (headers next + BitVec.ofNat 64 i) 8 := by
    have loc : (headers next + BitVec.ofNat 64 i).toNat = (headers next).toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact last (by omega) (by omega)
  cases ok with
  | false =>
    rw [DecisionAt, ite_eq_right (by decide)] at item
    obtain ⟨result, finished⟩ := home.finishFalse exited.success (by simp) (by simp) stack
      (item.after slot) (by omega) slots
    exact ⟨result, ⟨b, z, out, popped, decided, exited, finished⟩⟩
  | true =>
    rw [DecisionAt, ite_eq_left rfl] at item
    have held : Core.Output.Holds out.mem (headers next) (Core.SequencePool.payload 2)
        (Core.SequencePool.payload 2 + 1) [1] := by
      refine ⟨item.1.after slot, fun i hi => ?_⟩
      have : i = 0 := by simpa using hi
      subst i
      have same := last (x := Core.SequencePool.payload 2 + word 0) (n := 1)
        (by decide) (by decide)
      rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
      have eq := congrArg (BitVec.truncate 8) same
      exact (by simpa [BitVec.zeroExtend, BitVec.truncate] using eq :
        out.mem (Core.SequencePool.payload 2 + word 0) = _).trans (item.2 0 hi)
    obtain ⟨result, finished⟩ := home.finishTrue exited.success (by simp) (by simp)
      (trueStack few two slots stack held) valid
    exact ⟨result, ⟨b, z, out, popped, decided, exited, by simpa [pushStatus] using finished⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
