import BtcLean.Impl.ISA.RV64.EngineWitnessDup
import BtcLean.Impl.ISA.RV64.ExecuteSwitchPair
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The first locking opcode in a legacy key-hash spend on RV64

  The selected input supplies two arbitrary nonempty pushes.
  The constructor parses both scripts with zero flags. The
  existing allocation and conversion service supplies the replies.

  Checked claims:
  * At the locking Step after OP_DUP, the tokenizer points at
    OP_HASH160. The opcode index and operation count are both one.
  * The first slot still holds the first payload. The next two
    slots point to the same bytes in the unlocking script.

  Execution stops before OP_HASH160. Neither payload has to be a
  valid signature or public key for this prefix.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The concrete engine returns from construction, processes the
unlocking pushes, switches scripts and calls Step a second time
on the P2PKH script with the duplicated key above the signature. -/
def Run (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  let m := DupLayout.memory i count sig pk
  let r := Split.regs i pk
  ∃ s u, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      r m 0xc000 (word sig.length) (word sig.length) s ∧
    ViaConversion permissions (prior 5) respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s 0x5000) u ∧
    PushReady live m old (window 0) (window 2) 0x5000 (r 27) 0x9000 1 pk 0 25 2 0 0 u ∧
    PushItems permissions live m old (window 2) 0xc000 sig.length [signature, key] u.mem ∧
    CheckedArrives permissions u (fun w =>
      PushReady live m old (window 0) (window 2) 0x5000 (r 27) 0x9000 1 pk 1 25 3 1 1 w ∧
      PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature w.mem ∧
      PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key w.mem ∧
      PushItem permissions live m old (window 2) 0xc000 2 signature.byteSize sig.length key w.mem ∧
      PushControl (window 0) s.mem w.mem ∧
      w.pc = btcdRV64EngineStepBase ∧ w.mem 0x9001 = 0xa9 ∧
      readLE w.mem (window 0 + 160) 8 = 1 ∧ readLE w.mem (window 0 + 376) 8 = 1)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

/-- For any represented input index, two unlocking pushes and any
20-byte hash reach the start of the OP_HASH160 Step with all three
stack entries intact. -/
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
  let e := DupLayout.entry ok valid fit
  obtain ⟨env, support⟩ := DupLayout.setup ok
  have image := DupLayout.image ok
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses sigSmall
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (encoding ▸ keyHashParses size) pkSmall
  have nonempty : 0 < sig.length :=
    List.length_pos_of_ne_nil fun eq => absurd (unlock.nil_iff.mp eq) (by simp)
  have nz : word sig.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    simp [word] at len
    omega
  have off (bit : Word) : ((r 15).truncate 32).zeroExtend 64 &&& bit = 0 := by
    change (0 : Word) &&& bit = 0
    simp
  have room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by
    rw [DupLayout.guard ok]
    decide
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash (sig := sig) env e (.inl nz) (off 32) (off 1024) (.inl (off 1))
      rfl first.access.guard room objects apart stackClear image first second rfl sigSmall
      pkSmall support stackAllocations (off 256) (off 4096) transaction
      (show (0x5000 : Word) &&& ~~~1 = 0x5000 by decide)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  obtain ⟨away, frame, array, _⟩ := Split.callsAt _ _ _ _ _ ret
  have images : Images permissions live old m :=
    ⟨DupLayout.reload ok 19 rfl (text 27 rfl (by decide +kernel)),
      DupLayout.reload ok 20 rfl (text 28 rfl (by decide +kernel)),
      DupLayout.reload ok 18 rfl (text 26 rfl (by decide +kernel))⟩
  have drop : DropImages permissions live old m :=
    ⟨DupLayout.reload ok 27 rfl (text 35 rfl (by decide +kernel)),
      DupLayout.reload ok 14 rfl (text 22 rfl (by decide +kernel)),
      DupLayout.reload ok 10 rfl (text 18 rfl (by decide +kernel)),
      DupLayout.reload ok 36 rfl (descriptor 43 rfl (by decide +kernel))⟩
  obtain ⟨u, via, ready, items, w, path, next, original, top, copy, control⟩ :=
    executePairDup (ra := 0x5000) (pk := 169 :: 20 :: (h ++ [136, 172]))
      ret env images image first second
      (DupLayout.reload ok 16 rfl (text 24 rfl (by decide +kernel)))
      (DupLayout.reload ok 22 rfl (text 30 rfl (by decide +kernel))) (DupLayout.helper ok)
      (fun _ _ => outside (by decide) (by decide)) (by rw [DupLayout.guard ok]; decide)
      Dup.frame (readable (by decide)) rfl stackClear apart away frame array drop dropLive
      (priorSpan (by decide)) (priorSpan (by decide)) (conversion _) (off 32) nonempty sigSmall
      unlock (by simp) rfl pkSmall
  have cap : (r 12).toNat = 25 := by
    change (word pk.length).toNat = 25
    rw [pkSize]
    decide
  have bytes : e.cap.toNat = sig.length := by
    change (word sig.length).toNat = sig.length
    simp [word]
    omega
  rw [cap] at ready next
  rw [bytes] at items original top copy
  exact ⟨s, u, ret, via, ready, items, w, path, next, original, top, copy, control, next.pc,
    next.input.view.contents 1 (by simp), next.opcode, next.charged⟩

/-- Each byte of the selected input script and of the corresponding
coin's locking script is present in the caller memory used by the run. -/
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
  have valid : i < tx.body.inputs.val.length := by
    rw [← ordered]
    exact (List.getElem?_eq_some_iff.mp spent).choose
  have ok := DupLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    (show (Script.payToPubKeyHashScript h).length ≤ 10000 by rw [keyHashLength size]; decide)
  refine ⟨reach (List.getElem?_eq_some_iff.mp selected).choose fit unlock size, ?_, ?_⟩
  · rw [unlocking]
    exact SplitFixture.unlocking ok
  rw [locking]
  exact SplitFixture.locking ok

/-- The same prefix runs for the two scripts selected by a transaction
input and its corresponding spent coin. -/
theorem selected {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig)
    (locking : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21) :
    Run i tx.body.inputs.val.length sig h signature key := by
  exact (selectedBytes ordered selected spent unlocking locking unlock size fit).1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
