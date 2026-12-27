import BtcLean.Impl.ISA.RV64.ScriptHashCommit

/-!
  # The locking script of a P2SH output on RV64

  Checked claims:
  * Every run executes OP_HASH160, the push of the commitment and OP_EQUAL.
  * The Boolean on the stack then says if the top item hashes to the
    commitment.
  * The premises of the loop hold again.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra data cap value vcap : Word}
  {digest item : List UInt8} {step : State} {depth d e k fee : Nat}

/-- From the first opcode of the locking script, every run gets to its end. -/
theorem judgeRun (make : CreatesHash p lib H) (hash : Hashes160 p lib H e fee)
    (makes : GoType.Makes p lib H k)
    (w : World p H I m old g vm pair main depth)
    (deep : 432 ≤ depth ∧ 288 + e ≤ depth ∧ 296 + k ≤ depth)
    (code : Handlers p I m) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (size : digest.length = 20)
    (script : ParseInput p I m old g data cap ([0xa9, 0x14] ++ digest ++ [0x87]))
    (ready : PushReady (Wide H I old) m old vm main ra g data 1
      ([0xa9, 0x14] ++ digest ++ [0x87]) 0 cap.toNat (d + 1) 0 0 step)
    (bound : d + 2 ≤ 1000)
    (elem : SliceAt step.mem (StackPush.slot main d) value (word item.length) vcap)
    (input : Span I value item.length ∧ Span p.readable value item.length)
    (contents : ∀ i (hi : i < item.length), m (value + word i) = item[i].toBitVec)
    (fits : item.length ≤ vcap.toNat ∧ vcap.toNat < 2 ^ 63) (short : item.length < 2 ^ 61)
    (room : H.charge 20 + fee + H.charge 1 ≤ H.room m)
    (next : ∀ u ptr bit, bit = decide (Hash160.hash160 item = digest) →
      Advanced p H I m step.mem old g vm pair main ra data 1 ([0xa9, 0x14] ++ digest ++ [0x87])
        depth 23 cap.toNat (d + 1) 2 2 (H.charge 20 + fee + H.charge 1) d u →
      (bit = true → GoOwned p H ⟨base old, depth, 392⟩ I ptr 1 u.mem ∧ u.mem ptr = 1 ∧
        DisjointRead ptr 1 vm 440 ∧ DisjointRead ptr 1 main (24 * 1003)) →
      SliceAt u.mem (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat) →
      Served p lib post u) :
    Served p lib post step := by
  have length : ([0xa9, 0x14] ++ digest ++ [0x87]).length = 23 := by simp [size]
  have byte : ([0xa9, 0x14] ++ digest ++ [0x87])[22]'(by omega) = 0x87 := by simp [size]
  have valid : ScriptIndex 1 := by
    unfold ScriptIndex
    decide
  refine commitRun (pos := 0) make hash w ⟨deep.1, deep.2.1⟩ code aligned apart size script
    (rest := [0x87]) (by simp) (by simp) (by simpa using script.valid) ready valid (by omega)
    (by decide) bound elem input contents
    fits short (by omega) fun t heap left at_ => ?_
  have code1 := code.after at_.frame (J := fun x => I x ∨ Inner left 20 x) fun _ => .inl
  refine equalStep makes at_.world ⟨deep.1, deep.2.2⟩ code1 aligned apart at_.script at_.ready valid
    (by omega) (by decide) (by omega) (by omega) byte at_.second at_.first at_.lefts at_.rights
    at_.distinct (by have := at_.grown.room; omega) fun u ptr bit answer adv object item => ?_
  have same : ∀ x, I x → u.mem x = m x := fun x mem =>
    (adv.frame.same x (.inl mem)).trans (at_.frame.same x mem)
  have grown := at_.grown.trans adv.grown
  have frame := w.frame.lifted grown same
  refine next u ptr bit (answer.trans (decide_eq_decide.mpr at_.answer)) ⟨adv.after.rebase,
    w.after frame grown script, frame, grown, at_.engine.trans adv.engine, adv.saved,
    fun i hi off fits => (adv.slots i hi off fits).trans (at_.slots i hi off fits)⟩
    (fun yes => ?_) item
  obtain ⟨own, one, miss⟩ := object yes
  exact ⟨{ own with apart := fun x mem => own.apart x (.inl mem) }, one, miss⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
