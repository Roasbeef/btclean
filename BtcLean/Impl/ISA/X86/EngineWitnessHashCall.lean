import BtcLean.Impl.ISA.X86.EngineWitnessKeyHash
import BtcLean.Impl.ISA.X86.ExecuteHashStep

/-!
  # The x86-64 P2PKH caller through its second dispatch

  The linked Step before OP_HASH160 has already run OP_DUP. The next
  Step charges the new operation, advances the tokenizer and calls
  the hash routine. The routine itself has yet to run.

  Checked claims:
  * The actual call receives the same engine with three live headers.
  * Both references to the public key point into the unlocking script.
  * The previous concrete OP_DUP caller suffices to reach this call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live prior priorSpan window)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The full checked constructor and Execute prefix stops at the
first instruction of opcodeHash160. The original two payloads and
the duplicate still refer to the selected unlocking bytes. -/
def HashRunAt (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (v : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  let r := Split.regs i pk
  ∃ s u w, Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
      r .unknown m 0xc000 (word sig.length) (word sig.length) s ∧
    ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
      (invoke s 0x5000) u ∧
    CheckedTrace permissions u w ∧
    PushReady live m old 0 (window 0) (window 2) (r 5) 0x5000 (r 14) 0x9000 1 pk 1 25 3 1 1 w ∧
    Hash160Path permissions live m old 0 (window 0) (window 2) (r 5) 0x5000 (r 14)
      0x9000 1 pk 1 25 3 1 1 w v ∧
    v.pc = btcdAMD64OpcodeHash160Base ∧
    readLE v.mem (window 0 + 376) 8 = 2 ∧ readLE v.mem (window 0 + 160) 8 = 1 ∧
    PushItem permissions v.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
    PushItem permissions v.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1 key ∧
    PushItem permissions v.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 2 key

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- A checked script switch and OP_DUP return continue through the
next linked Step, keeping the signature and both key headers. -/
theorem toHashFrom {s u w : State} {m : Memory}
    (ret : Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
      (Split.regs i (Script.payToPubKeyHashScript h)) .unknown m 0xc000 (word sig.length)
      (word sig.length) s)
    (via : ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
      (invoke s 0x5000) u)
    (path : CheckedTrace permissions u w)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 1 25 3 1 1 w)
    (original : PushItem permissions w.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature)
    (top : PushItem permissions w.mem (window 2) 0xc000 sig.length
      signature.byteSize sig.length 1 key)
    (copy : PushItem permissions w.mem (window 2) 0xc000 sig.length
      signature.byteSize sig.length 2 key)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (first : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (second : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m)
    (small : sig.length ≤ 10000) (size : h.length = 20) :
    ∃ v, HashRunAt m i sig h signature key v ∧
      Hash160Path permissions live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
        0x9000 1 (Script.payToPubKeyHashScript h) 1 25 3 1 1 w v := by
  let r := Split.regs i (Script.payToPubKeyHashScript h)
  have clear := (objectsClear ret apart).1
  have outside := (Split.callsAt _ _ _ _ _ ret).1
  obtain ⟨_, _, _, _, success⟩ := id ret
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨_, v, run⟩ := PushReady.hash160 (r := r) (capacity := word 25)
    (count := 1) ready success env images image second code stackClear clear outside bound
      (by decide) (by decide) Dup.frame rfl
  have raw : (word sig.length).toNat = sig.length := by
    simp [word]
    omega
  have extend {offset j : Nat} {token : Script.Token}
      (item : PushItem permissions w.mem (window 2) 0xc000 sig.length offset sig.length j token)
      (bound : j < 3) :
      PushItem permissions v.mem (window 2) 0xc000 sig.length offset sig.length j token := by
    have extend' := fun x =>
      run.item (start := offset) (token := token) (j := j) x first ready.kept bound
    rw [raw] at extend'
    exact extend' item
  obtain ⟨_, _, _, _, selected, _, call⟩ := id run
  exact ⟨v, ⟨s, u, w, ret, via, path, ready, run, call.pc,
    (call.engine 376 8 (by decide)).trans selected.charged,
    (call.engine 160 8 (by decide)).trans selected.position,
    extend original (by decide), extend top (by decide), extend copy (by decide)⟩, run⟩

/-- The original three-item stack survives through the same checked call. -/
theorem toHash {s u w : State} {m : Memory}
    (ret : Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
      (Split.regs i (Script.payToPubKeyHashScript h)) .unknown m 0xc000 (word sig.length)
      (word sig.length) s)
    (via : ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
      (invoke s 0x5000) u)
    (path : CheckedTrace permissions u w)
    (ready : PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 1 25 3 1 1 w)
    (original : PushItem permissions w.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature)
    (top : PushItem permissions w.mem (window 2) 0xc000 sig.length
      signature.byteSize sig.length 1 key)
    (copy : PushItem permissions w.mem (window 2) 0xc000 sig.length
      signature.byteSize sig.length 2 key)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (first : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (second : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (code : DispatchImages permissions live old m)
    (small : sig.length ≤ 10000) (size : h.length = 20) :
    ∃ v, HashRunAt m i sig h signature key v := by
  obtain ⟨v, run, _⟩ :=
    toHashFrom ret via path ready original top copy env images image first second code small size
  exact ⟨v, run⟩

/-- The indexed caller reaches the OP_HASH160 entry with the original
three-item stack and operation count two. -/
def HashRun (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ∃ v, HashRunAt (DupLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key v

/-- The checked OP_DUP run on the original input layout continues
through the OP_HASH160 call with the same engine and source scripts. -/
theorem dispatch (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashRun i count sig h signature key := by
  obtain ⟨s, u, ret, via, _, _, _, w, path, ready, original, top, copy, _⟩ :=
    reach valid fit unlock size
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DupLayout.ordered valid fit small short
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at second
  exact toHash ret via path ready original top copy (DupLayout.setup ok)
    (DupLayout.executeCode ok) (DupLayout.parser ok) first second (DupLayout.dispatchCode ok)
    small size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
