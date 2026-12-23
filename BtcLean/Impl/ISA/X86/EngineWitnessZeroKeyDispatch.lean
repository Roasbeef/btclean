import BtcLean.Impl.ISA.X86.EngineWitnessFlagDispatch
import BtcLean.Impl.ISA.Spend.ZeroKeyPush
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyDup

/-!
  # Dispatching HASH160 on the empty x86-64 item

  Checked claims:
  * The measured OP_DUP continuation selects the linked HASH160 handler
    with both empty headers and the signature still in their slots.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window)
open X86.NewEngine X86.Execute

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m : Memory} {flags : Script.Flags} {s t v : State}

/-- The handler dispatch retains all three slots and preserves the
constructor fields and code separator. -/
theorem Duplicated.dispatchZeroKey
    (path : Duplicated m sig hash signature ⟨op, []⟩ s t)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ∃ v, Dispatched m sig hash signature ⟨op, []⟩ s t v := by
  have small := seq.length.trans (by decide : 530 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have source := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses small
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn ok) (keyHashParses size) short
  rw [keyHashLength size] at second
  unfold Constructed at built
  have clear := (objectsClear built apart).1
  have outside := (Split.callsAt _ _ _ _ _ built).1
  obtain ⟨_, _, _, _, success⟩ := built
  obtain ⟨_, _, _, _, _, ready, first, top, copy, fixed, reset⟩ := id path
  obtain ⟨_, v, call⟩ :=
    PushReady.hash160 (r := registers flags i (Script.payToPubKeyHashScript hash))
      (capacity := word 25) (count := 1) ready success (DigestLayout.setupIn ok)
      (DigestLayout.executeCodeIn ok) (DigestLayout.parserIn ok) second
      (DigestLayout.dispatchCodeIn ok) stackClear clear outside short (by decide)
      (by decide) Dup.frame rfl
  have raw : (word sig.length).toNat = sig.length := by simp [word]; omega
  have move {offset j : Nat} {token : Script.Token}
      (item : PushItem permissions t.mem (window 2) 0xc000 sig.length offset sig.length j token)
      (bound : j < 3) :
      PushItem permissions v.mem (window 2) 0xc000 sig.length offset sig.length j token := by
    have moved := fun x =>
      call.item (start := offset) (token := token) (j := j) x source ready.kept bound
    rw [raw] at moved
    exact moved item
  have same : ∀ a n, KeyHash.FixedRead a n → readLE v.mem a n = readLE t.mem a n := by
    intro a n read
    obtain ⟨_, _, checked, _, jump, _, target⟩ := call
    rw [target.memory]
    exact ((read.dup.2.1.storeField 128 8 (by decide)).read_store _ _).trans
      (read.counted checked jump)
  exact ⟨v, path, call, move first (by decide), move top (by decide), move copy (by decide),
    fun a n read => (same a n (.inl read)).trans (fixed a n read),
    (same _ _ (.inr ⟨rfl, rfl⟩)).trans reset⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
