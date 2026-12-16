import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyImage

/-!
  # Arguments at the RV64 legacy signature hash entry

  The checker owns the selected transaction, script code and spent
  amount. The state at the linked entry supplies the actual registers
  and bytes. The digest here is a functional read of those objects.
  Executing the linked hash routine is a separate step.

  Checked claims:
  * Every reserved transaction and checker byte is readable and
    lies outside the writable regions.
  * The hash mode in the ABI word recovers the unsigned method byte.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Core.Legacy.Readback (signingBytes signingHash)
open VerifySequencePool (permissions)
open Tokenizer (word)

/-- The static checker and transaction regions have read-only access. -/
theorem legacy_access {a : Word} (inside : Core.Legacy.region a) :
    permissions.readable a ∧ ¬permissions.writable a := by
  unfold Core.Legacy.region at inside
  simp only [permissions]
  omega

/-- The hash-type word recovers the full unsigned byte, including ANYONECANPAY. -/
theorem method_of_word (method : UInt8) :
    UInt32.ofNat (word method.toNat).toNat = method.toUInt32 := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := method.toNat_lt; omega)]
  apply UInt32.toNat_inj.mp
  rw [UInt8.toNat_toUInt32]
  change method.toNat % 2 ^ 32 = method.toNat
  have := method.toNat_lt
  omega

/-- All selected arguments and the independent digest at the actual call. -/
structure SelectedHash (tx : Tx) (i : Nat) (coin : Coin) (hash signature : List UInt8)
    (method : UInt8) (t : State) : Prop where
  /-- The next instruction belongs to the linked hash function. -/
  pc : t.pc = coreRV64SignatureHashBase
  /-- The callee sees the linked image. -/
  mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash t.mem
  /-- The full callee image has execute access. -/
  executable : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size
  /-- All of the original caller bytes in the two reserved regions remain live. -/
  kept : Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image tx.body i coin) t.mem
  /-- The guest can read these bytes and cannot overwrite them. -/
  access : ∀ {a}, Core.Legacy.region a → permissions.readable a ∧ ¬permissions.writable a
  /-- The saved checker supplies the selected fields and a null cache. -/
  checker : Core.CheckerFields t.mem (t.regs 8) Core.Legacy.transaction i coin.output.value.toBitVec
  /-- The transaction records and script ranges describe the original body. -/
  body : Core.Legacy.BodyAt t.mem tx.body
  /-- The ABI transaction argument points at the installed body. -/
  transaction : t.regs 12 = Core.Legacy.transaction
  /-- The signed word load supplies the exact input number. -/
  index : t.regs 13 = word i
  /-- The hash method is the last byte of the original signature. -/
  mode : t.regs 14 = word method.toNat
  /-- The amount argument points at the spent value. -/
  amount : readLE t.mem (t.regs 15) 8 = coin.output.value.toBitVec
  /-- The hash call uses base signature verification. -/
  version : t.regs 16 = 0
  /-- The precomputed transaction cache is absent. -/
  cache : t.regs 17 = 0
  /-- The signature vector lost its last byte and retained its full capacity. -/
  payload : Core.Output.Holds t.mem (t.regs 9) Core.SequencePool.signatureBuffer
    (Core.SequencePool.signatureBuffer + word signature.length) signature.dropLast
  /-- The checker and script arguments yield the specified legacy digest. -/
  digest :
    signingHash (signingBytes t.mem (t.regs 8) (t.regs 11) (UInt32.ofNat (t.regs 14).toNat)) =
      Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
