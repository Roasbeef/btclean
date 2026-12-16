import SailExecuteKeyShaThrough
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-!
  # Reading both arguments from paired SHA-256 and RIPEMD-160 calls

  Evaluate the slice readers at the reached register arguments.
  The two fixtures have different signatures and pass the same
  65-byte key to SHA-256.

  Checked claims:
  * The measured key's SHA-256 digest is the actual Write input.
  * Both fixtures produce the same Write input for every choice
    of private SHA-256 scratch.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness.KeyHash (shaReply)
open Tokenizer (sliceBase)
open Spend.LegacyHashExample

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {t u w : State} {tx : Tx}
  {input : TxIn} {coins : List Coin} {coin : Coin} {back a : State} {scratch : Memory}

/-- Reading the reached SHA-256 slice gives the second push.
The Write slice is the SHA-256 of that first measured slice. -/
theorem WriteSelected.reads (path : WriteSelected tx coins i input coin h signature key
    u back t w) :
    let source := ShaReply.argument u.mem (u.regs 10) (u.regs 11)
    source = key.data ∧ ShaReply.argument w.mem (w.regs 11) (w.regs 12) =
      Sha256.sha256 source := by
  obtain ⟨_, _, len, actual, _, _, _, _, size, _, digest, _⟩ := path.arguments
  obtain ⟨⟨⟨_, _, _, ⟨_, _, _, _, small, _⟩, _⟩, _⟩, _⟩ := path
  have source := ShaReply.reads len (by omega) actual
  refine ⟨source, ?_⟩
  rw [source]
  exact ShaReply.reads (by rw [size, Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide) digest

/-- One fixture reaches the measured SHA request and every choice
of its scratch produces a Write call with the expected digest. -/
def WriteExample (f : Fixture) (digest : List UInt8) : Prop :=
  ∃ u, WriteThrough f.tx allCoins 2 f.input f.coin f.hash f.signature f.key u ∧
    ∀ heap, ∃ back t w, shaReply heap u = some back ∧
      WriteSelected f.tx allCoins 2 f.input f.coin f.hash f.signature f.key u back t w ∧
      u.regs 10 = 0xc049 ∧ u.regs 11 = 65 ∧
      ShaReply.argument u.mem (u.regs 10) (u.regs 11) = f.key.data ∧
      w.pc = btcdRV64RipemdWriteBase ∧ w.regs 12 = 32 ∧
      ShaReply.argument w.mem (w.regs 11) (w.regs 12) = digest

private theorem writeExample {f : Fixture} (fields : AllFields f)
    (ptr : sliceBase 0xc000 f.signature.byteSize f.input.scriptSig.code.val.length
      f.key.opcode = 0xc049)
    (length : word f.key.data.length = 65) :
    WriteExample f (Sha256.sha256 f.key.data) := by
  obtain ⟨⟨_, weight, member⟩, _, spent, _⟩ := fields
  obtain ⟨u, run⟩ := write_of_weight weight member f.selected spent f.seq f.pk f.size
  refine ⟨u, run, ?_⟩
  intro heap
  obtain ⟨back, t, w, yes, path⟩ := run.witness heap
  obtain ⟨_, addr, n, _, pc, _, _, _, size, _⟩ := path.arguments
  obtain ⟨source, digest⟩ := path.reads
  rw [source] at digest
  exact ⟨back, t, w, yes, path, addr.trans ptr, n.trans length, source, pc, size, digest⟩

/-- The two different signatures leave the same key and its
32-byte SHA-256 digest at the paired request boundaries. -/
theorem writeExamples :
    let digest := Sha256.sha256 signedAll.key.data
    signedAll.signature.data ≠ invalidAll.signature.data ∧
    WriteExample signedAll digest ∧ WriteExample invalidAll digest :=
  ⟨all_preimages.2.1, writeExample signedAll_fields (by decide +kernel) (by decide +kernel),
    writeExample invalidAll_fields (by decide +kernel) (by decide +kernel)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.WriteSelected.reads
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.writeExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
