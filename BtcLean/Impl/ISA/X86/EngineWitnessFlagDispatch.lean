import BtcLean.Impl.ISA.X86.EngineWitnessFlagDup

/-!
  # x86-64 dispatch to opcodeHash160 with the original flag word

  The caller advances the tokenizer and increments the counter, then
  pushes a link to the dispatcher. The argument registers and fixed
  fields still identify the same initialized engine.

  Checked claims:
  * The duplicated key following OP_0 reaches the hash handler.
  * The actual hash handler receives all three live items.
  * The handler sees the fixed fields and the original flag word.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window)
open X86.NewEngine X86.Execute

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {flags : Script.Flags} {s t v : State}

/-- Execute consumed the two pushes and OP_DUP, then reached the
actual HASH160 call without changing any of the three live payloads. -/
structure Dispatched (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s t v : State) : Prop where
  /-- The public call on the returned engine reaches the post-DUP Step. -/
  start : Duplicated m sig hash signature key s t
  /-- The charged opcode called the linked hash handler. -/
  call : Hash160Path permissions live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000
    0x9000 1 (Script.payToPubKeyHashScript hash) 1 25 3 1 1 t v
  /-- The original signature occupies slot zero. -/
  signatureItem : PushItem permissions v.mem (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The original key occupies slot one. -/
  keyItem : PushItem permissions v.mem (window 2) 0xc000 sig.length
    signature.byteSize sig.length 1 key
  /-- Slot two is a second reference to the original key. -/
  copy : PushItem permissions v.mem (window 2) 0xc000 sig.length
    signature.byteSize sig.length 2 key
  /-- The fixed fields retain their values from the constructor. -/
  fixed : LockFields (window 0) (window 1) s.mem v.mem
  /-- The code separator remains at the start of the locking script. -/
  reset : readLE v.mem (window 0 + 168) 8 = 0

/-- After either unlocking form the measured DUP reaches
the original hash handler on the same key. -/
theorem Duplicated.dispatchInitial
    (path : Duplicated m sig hash signature key s t)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ v, Dispatched m sig hash signature key s t v := by
  have small := seq.pairLength.trans (by decide : 1050 ≤ 10000)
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

/-- The post-DUP Step charges the next opcode and reaches the linked
HASH160 handler with all three payloads and the same constructor fields. -/
theorem Duplicated.dispatch (path : Duplicated m sig hash signature key s t)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ v, Dispatched m sig hash signature key s t v := by
  exact Duplicated.dispatchInitial path built ok (.inl seq) size

/-- The hash handler can read the original consensus flags and
transaction from the receiver passed by its actual caller. -/
theorem Dispatched.view (path : Dispatched m sig hash signature key s t v)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s) :
    ConstructorView m v.mem flags i :=
  built.view.after path.fixed

/-- Live regions outside the constructor frame survive through the
checked call to the hash handler. -/
theorem Dispatched.kept (path : Dispatched m sig hash signature key s t v) :
    Core.Heap.Preserved live old 296 m v.mem := by
  obtain ⟨_, _, _, _, _, _, target⟩ := path.call
  exact target.kept

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
