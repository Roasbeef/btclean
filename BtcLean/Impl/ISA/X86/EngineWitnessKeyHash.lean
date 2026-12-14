import BtcLean.Impl.ISA.X86.EngineWitnessDup
import BtcLean.Impl.ISA.X86.ExecuteSwitchPair
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The x86-64 btcd caller through the first P2PKH opcode

  The two input pushes can use any complete length encoding.
  This prefix reaches OP_HASH160 without validating either item.

  Checked claims:
  * The indexed NewEngine caller parses both scripts and returns.
  * Execute preserves the two unlocking payloads, switches scripts
    and completes OP_DUP with the copy aliasing the public key.
  * At byte one the next Step sees OP_HASH160 and one charged operation.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live prior priorSpan window)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- After the linked constructor return and both unlocking pushes,
Execute crosses the DropN conversion and enters the locking script.
The next Step follows OP_DUP with both key slots referencing scriptSig. -/
def Run (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  let m := DupLayout.memory i count sig pk
  let r := Split.regs i pk
  ∃ s u, Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
      r .unknown m 0xc000 (word sig.length) (word sig.length) s ∧
    ViaConversion permissions (prior 5) respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
      (invoke s 0x5000) u ∧
    PushReady live m old 0 (window 0) (window 2) (r 5) 0x5000 (r 14) 0x9000 1 pk 0 25 2 0 0 u ∧
    PushItems permissions u.mem (window 2) 0xc000 sig.length sig.length [signature, key] ∧
    CheckedArrives permissions u (fun w =>
      PushReady live m old 0 (window 0) (window 2) (r 5) 0x5000 (r 14) 0x9000 1 pk 1 25 3 1 1 w ∧
      PushItem permissions w.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature ∧
      PushItem permissions w.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 1 key ∧
      PushItem permissions w.mem (window 2) 0xc000 sig.length signature.byteSize sig.length 2 key ∧
      PushControl (window 0) u.mem w.mem ∧
      w.pc = btcdAMD64EngineStepBase ∧ w.mem 0x9001 = 0xa9 ∧
      readLE w.mem (window 0 + 160) 8 = 1 ∧ readLE w.mem (window 0 + 376) 8 = 1)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- Two unlocking pushes and a 20-byte hash suffice to reach the
locking Step after OP_DUP on the represented input. -/
theorem reach (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    Run i count sig h signature key := by
  let pk := 118 :: 169 :: 20 :: (h ++ [136, 172])
  let r := Split.regs i pk
  let m := DupLayout.memory i count sig pk
  have sigSmall := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have encoding : Script.payToPubKeyHashScript h = pk := keyHashEncoding size
  unfold Run
  rw [encoding]
  have pkSize : pk.length = 25 := encoding ▸ keyHashLength size
  have pkSmall : pk.length ≤ 10000 := by omega
  have ok := DupLayout.ordered valid fit sigSmall pkSmall
  let e := DupLayout.entry valid fit sigSmall pkSmall
  have env := DupLayout.setup ok
  have image := DupLayout.parser ok
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses sigSmall
  have parsed : Parses pk := encoding ▸ keyHashParses size
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) parsed pkSmall
  have pos : 0 < sig.length :=
    List.length_pos_of_ne_nil fun nil => absurd (unlock.nil_iff.mp nil) (by simp)
  have link : readLE m (r 4) 8 = 0x5000 := Segment.readField (i := 7) ok rfl
  have guard : readLE m (r 14 + 16) 8 = 0x7000 := Segment.readField (i := 6) ok rfl
  have off (bit : Nat) : (((r 8).truncate 32).zeroExtend 64).getLsbD bit = false := by
    rw [show r 8 = 0 from rfl]
    simp
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash (sig := sig) (r := r) (fs := 0) (f := .unknown) env e
      (.inl (nonzeroScript pos sigSmall)) (off 5) (off 10) (.inl (off 0)) rfl rfl rfl
      first.access.guard (by rw [guard]; decide) objects Split.clearAt Push.free image
      first second rfl sigSmall pkSmall (DupLayout.stackSetup ok) stackAllocations (off 8) (off 12)
      transaction (by rw [link]; decide)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  obtain ⟨u, via, ready, items, user, w, path, next, original, top, copy, control⟩ :=
    executePairDup (ra := 0x5000) (pk := 169 :: 20 :: (h ++ [136, 172])) ret env
      (DupLayout.executeCode ok) image first second (DupLayout.dispatchCode ok)
      (DupLayout.helper ok) Dup.frame (by rw [guard]; decide) rfl stackClear apart
      (Split.callsAt _ _ _ _ _ ret).1 (DupLayout.dropCode ok)
      ⟨dropLive, priorSpan (by decide), priorSpan (by decide)⟩ (priorSpan (by decide))
      (conversion _) (off 5) pos sigSmall unlock (by simp) rfl pkSmall parsed
  have cap : (r 1).toNat = 25 := by
    change (word pk.length).toNat = 25
    rw [pkSize]
    decide
  have raw : e.cap.toNat = sig.length := by
    change (word sig.length).toNat = sig.length
    simp [word]
    omega
  rw [cap] at ready next
  rw [raw] at items original top copy
  exact ⟨s, u, ret, via, ready, items, user, w, path, next, original, top, copy, control,
    next.entry.1, next.input.view.contents 1 (by simp), next.position, next.charged⟩

/-- Both selected scripts can be read back from the exact memory
used to reach the Step following OP_DUP. -/
theorem selectedBytes {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig)
    (locking : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    let m := DupLayout.memory i tx.body.inputs.val.length sig (Script.payToPubKeyHashScript h)
    Run i tx.body.inputs.val.length sig h signature key ∧
      (∀ j (hj : j < input.scriptSig.code.val.length),
        m (0xc000 + word j) = input.scriptSig.code.val[j].toBitVec) ∧
      (∀ j (hj : j < coin.output.scriptPubKey.code.val.length),
        m (0x9000 + word j) = coin.output.scriptPubKey.code.val[j].toBitVec) := by
  obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp selected
  obtain ⟨covered, _⟩ := List.getElem?_eq_some_iff.mp spent
  rw [ordered] at covered
  have small : (Script.payToPubKeyHashScript h).length ≤ 10000 :=
    (keyHashLength size).le.trans (by decide)
  have ok := DupLayout.ordered covered fit (unlock.pairLength.trans (by decide)) small
  refine ⟨reach valid fit unlock size, ?_⟩
  rw [unlocking, locking]
  exact ⟨SplitFixture.unlocking ok, SplitFixture.locking ok⟩

/-- The selected input and spent coin determine the two programs
in the concrete constructor and the subsequent Step calls. -/
theorem selected {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig)
    (locking : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    Run i tx.body.inputs.val.length sig h signature key :=
  (selectedBytes ordered selected spent unlocking locking unlock size fit).1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
