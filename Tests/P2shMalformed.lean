import BtcLean.Impl.ISA.Spend.CandidateFour
import Tests.AxiomCommand

/-!
  # The P2SH flag and the last byte of a 23-byte lock

  The same spent bytes go through both constructors with BIP16 off
  and on. Replacing EQUAL by EQUALVERIFY keeps the length fixed and
  changes the template test. Both Core verifiers stop in scriptSig.

  Checked claims:
  * A failed first read and a failed second read each give three
    checked four-way rejections.
  * Only the enabled matching template yields btcd error 48.
    The other two btcd cases yield 27. Core always reports 15.
-/

namespace Tests.P2shMalformed

open BtcLean BtcLean.Script BtcLean.Impl.ISA
open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option warningAsError true
set_option maxRecDepth 65536

private def first : TxIn := ⟨⟨0, 0⟩, ⟨⟨[76], by decide⟩⟩, 0⟩
private def second : TxIn := ⟨⟨0, 0⟩, ⟨⟨[1, 42, 77, 0], by decide⟩⟩, 0⟩

private def tx (i : TxIn) : Tx :=
  let item : SegwitInput := ⟨i, ⟨[⟨[42], by decide⟩], by decide⟩⟩
  let out : TxOut := ⟨1, ⟨⟨[81], by decide⟩⟩⟩
  .segwit 2 ⟨[item], by change 1 < 2 ^ 64; decide⟩ ⟨[out], by decide⟩ 0
    ⟨item, List.mem_cons_self, List.cons_ne_nil _ _⟩

private def block (i : TxIn) : BtcLean.Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[tx i], by change 1 < 2 ^ 64; decide⟩⟩

private def coin (op : UInt8) : Coin :=
  ⟨⟨2, ⟨⟨169 :: 20 :: (List.replicate 20 0 ++ [op]), by simp⟩⟩⟩, ⟨1, false⟩⟩

private def enabled : Flags := { Flags.none with p2sh := true }

private def Returned (i : TxIn) (f : Flags) (op : UInt8) (code : Word) : Prop :=
  let c := coin op
  ∀ mr mx : Memory, scriptCheck f [c] 0 (tx i) = false ∧ ∃ rv x rc xc,
    Spend.Candidate.FourObserved mr mx f (tx i) 0 i c rv x rc xc ∧
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧
    readLE rv.mem (rv.regs 12) 8 = code ∧ readLE x.mem (x.regs 1) 8 = code ∧
    (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters f 9) 4).truncate 32 = 15

private def Cases (i : TxIn) : Prop :=
  Returned i .none 135 27 ∧ Returned i enabled 135 48 ∧ Returned i enabled 136 27

private theorem check (i : TxIn) (weight : (block i).WeightWithinLimit)
    (small : i.scriptSig.code.val.length ≤ 10000)
    (depth : (Token.readAll i.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll i.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬Spend.Parses i.scriptSig.code.val) : Cases i := by
  have run (f : Flags) (op : UInt8) :
      Returned i f op (Spend.Candidate.errorCode f (coin op).output.scriptPubKey.code.val) := by
    intro mr mx
    have len : (coin op).output.scriptPubKey.code.val.length = 23 := by simp [coin]
    obtain ⟨no, rv, x, rc, xc, path, _⟩ := Spend.Candidate.agree_four_of_weight
      (tx := tx i) (coins := [coin op]) (i := 0) (input := i) (coin := coin op)
      mr mx f weight List.mem_cons_self rfl rfl rfl small (by omega) depth bounds bad
    obtain ⟨a, b, c, d, _, _, _, _, _, _, e, g, _, _, h, k⟩ := path.readbacks
    exact ⟨no, rv, x, rc, xc, path, a, b, c, d, e, g, h, k⟩
  exact ⟨run .none 135, run enabled 135, run enabled 136⟩

private theorem atEntry : Cases first := by
  apply check
  · decide +kernel
  · decide
  · decide +kernel
  · have h : Token.readAll first.scriptSig.code.val = [] := by decide +kernel
    rw [h]
    simp
  · unfold Spend.Parses
    decide +kernel

private theorem afterPush : Cases second := by
  apply check
  · decide +kernel
  · decide
  · decide +kernel
  · have h : Token.readAll second.scriptSig.code.val = [⟨1, [42]⟩] := by decide +kernel
    rw [h]
    simp
  · unfold Spend.Parses
    decide +kernel

set_option linter.hashCommand false in
#assert_axioms atEntry
set_option linter.hashCommand false in
#assert_axioms afterPush

end Tests.P2shMalformed
