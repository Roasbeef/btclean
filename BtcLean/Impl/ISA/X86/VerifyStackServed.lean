import BtcLean.Impl.ISA.X86.CheckSigLibrary
import BtcLean.Impl.ISA.X86.VerifyStackAgree

/-!
  # P2PK on x86-64 with one concrete set of outside functions

  The agreement theorem asks for storage functions that stay away from the
  caller's memory and still grant 21 requests. This module shows that such
  functions exist at the state where VerifyScript calls EvalChecksig.

  Checked claims:
  * For every P2PK input covered by `agree_pubKey` there are storage
    functions, SHA-256 and libsecp256k1 with which EvalChecksig returns.
  * From every such return VerifyScript itself returns the Script verdict.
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

open Core.SequencePool (headers)
open Core.SecpParse (Faithful)
open Secp256k1 (Point)
open KeyHash (flagRegisters)
open SlotHeap (slotHeap)
open Spend (KeyScript PushSequence checkSigAnswer inputSpend)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {signature key : Script.Token} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {blank : Memory}

/-- The storage functions use the 64 MiB from here. The program has nothing
in this range. -/
def arena : Word := 0x80000000

/-- The program can read and write every byte of the arena. -/
theorem arenaData (j : Nat) (lt : j < 2 ^ 26) : Data permissions (arena + word j) := by
  have loc : (arena + word j).toNat = 0x80000000 + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, show arena.toNat = 0x80000000 from rfl]
    omega
  refine ⟨by omega, .inl ?_, .inr (.inl ?_)⟩
  · change (arena + word j).toNat < 0x90000000
    omega
  omega

/-- The arena lies above everything that the caller uses. -/
theorem arenaReserved (m : Memory) :
    Reserved (slotHeap (Data permissions) blank arena arenaData) m := by
  intro x low near
  have base : arena.toNat = 0x80000000 := rfl
  rw [BitVec.toNat_sub, base] at near
  omega

/-- For every P2PK spend there are outside functions with which the helper
returns, and then VerifyScript returns the verdict of the Script rule. -/
theorem served_pubKey (flags : Script.Flags) (limits : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature])
    (lock : KeyScript coin.output.scriptPubKey.code.val key) (keyed : 0 < key.data.length)
    (combo : flags.witness = true → flags.p2sh = true)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (faithful : Faithful encode pair) :
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let empty := (tx.inputWitness i).isEmpty
    let answer := checkSigAnswer flags (inputSpend coins i tx) .base pk signature.data key.data
    ∃ (p : Word) (capacity next : Nat) (t s c z u : State) (lib : Library),
      KeyRun flags (Core.Legacy.image tx.body i coin) sig pk signature key empty p capacity next
        t s c z u ∧
      Served permissions lib (Replied answer c) u ∧
      ∀ w, Replied answer c w →
        (∃ result, Returned flags signature key p next empty answer w result) ∧
        ∀ result, Returned flags signature key p next empty answer w result →
          Agrees flags coins i tx empty answer result := by
  intro sig pk empty answer
  obtain ⟨p, capacity, next, t, s, c, z, u, run, back⟩ :=
    KeyRun.agree (Core.Legacy.image tx.body i coin) flags ordered selected spent seq lock keyed
      combo
  obtain ⟨lib, heap, sha, secp⟩ := CheckSig.slotLibrary_covers (p := permissions)
    (encode := encode) (pair := pair) (blank := u.mem) (arena := arena) arenaData (by decide)
    (by decide) (by decide)
  have room : (slotHeap (Data permissions) u.mem arena arenaData).room u.mem 21 := by
    change 21 ≤ (SlotHeap.free u.mem arena u.mem).card
    rw [SlotHeap.free_blank]
    decide
  exact ⟨p, capacity, next, t, s, c, z, u, lib, run,
    run.served limits selected seq lock amount heap sha secp faithful
      (arenaReserved u.mem) room, back⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
