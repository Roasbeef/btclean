import SailExecuteKeyRipemdReturn

/-!
  # Publishing the actual HASH160 result in the paired handler

  The handler copies its returned result to the allocation it
  received before the hash call. It publishes a 20-byte slice
  above the two original unlocking items.

  Checked claims:
  * The checked store and its Sail execution share the same state.
  * The third stack slot points to the computed key digest, with
    the original signature and key still available.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions separate)
open PushFixture (ram ordinary below)
open EngineWitness.KeyHash (AfterHash HashUpdate PlacedHash PublishedStack)

set_option maxRecDepth 65536

variable {m : Memory} {sig : List UInt8} {signature key : Script.Token} {a b : State}

/-- Allocator ranges within the heap region allow ordinary writes. -/
theorem heapWrite {ptr : Word} {n : Nat}
    (lo : 0x4000000 ≤ ptr.toNat) (hi : ptr.toNat + n ≤ 0x4070000) :
    Span ram.writable ptr n :=
  EngineWitness.interval (hi.trans (by decide)) fun _ a b => .inr ⟨lo.trans a, b.trans_le hi⟩

/-- After Hash160 returns, only its opcode handler supplies instructions. -/
abbrev handlerText : Permissions :=
  withinText ram btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size

/-- The issued slice, paired segment and published stack have one
destination state. -/
structure Published (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (b c : State) : Prop where
  /-- The original client records the actual field and heap update. -/
  place : PlacedHash b c
  /-- The certified handler supplies the publication instructions. -/
  narrow : CheckedTrace handlerText b c
  /-- Sail retires the same instructions through the stack update. -/
  sail : Relation.ReflTransGen
    (PairedIn ram (singleImageFamily btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160)) b c
  /-- The first two items survive and the third holds the key digest. -/
  stack : PublishedStack m c.mem sig signature key

/-- The linked caller copies the returned twenty bytes into its
allocation and publishes that exact slice above the public key. -/
theorem publish (before : AfterHash m sig signature key a b)
    (setup : NewEngine.Setup permissions live old m) :
    ∃ c, Published m sig signature key b c := by
  have image := before.image
  obtain ⟨x, first, pc, stack, g, buf, _, copy⟩ :=
    Execute.fillHashObject (p := handlerText) image.1 (restricted image.2.1)
      (separate (by decide) (by decide +kernel) (by decide))
      (below (by decide)) (heapWrite (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) before.top
      ⟨by decide, below (by decide)⟩ before.result
  rw [← before.pc] at first
  have code := first.mapped image.1 (restricted (p := ram) image.2.1).2
  have receiver := (copy.1 _ _ (separate (by decide) (by decide) (by decide))).trans
    before.links.2.2
  obtain ⟨y, second, ready, top, gg, engine, ptr, main, len, same⟩ :=
    Execute.hashRoom (p := handlerText) (slots := 1003) (d := 2) code (restricted image.2.1)
      (stack.trans before.top)
      ⟨by decide, below (by decide)⟩ receiver (heapRead (by decide) (by decide)) (by decide)
      (before.head copy.1) (by decide) (by decide)
  rw [← pc] at second
  have env := setup.after before.data.kept
  have flag := (copy.1 _ _ (separate (by decide) (by decide) (by decide))).trans env.disabled
  obtain ⟨c, last, endAt, sp, thread, effect⟩ :=
    Execute.storeHash (p := handlerText) (second.mapped code (restricted (p := ram) image.2.1).2)
      (restricted image.2.1)
      (separate (by decide) (by decide +kernel) (by decide))
      (separate (by decide) (by decide +kernel) (by decide))
      (heapWrite (by decide) (by decide)) (by decide)
      (heapWrite (by decide) (by decide)) (by decide)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) ⟨by decide, below (by decide)⟩
      (same.symm ▸ flag)
      engine main len
  rw [← ready] at last
  rw [same, ptr, buf] at effect
  have path : CheckedTrace handlerText b c := first.trans (second.trans last)
  have change : HashUpdate b.mem c.mem := ⟨x.mem, copy, effect⟩
  have sail := oneSegment handlerFetches ordinary image.2.1 image.1 path (by rw [endAt]; decide)
  exact ⟨c, ⟨path.mono (textAllowed _ _), endAt, sp.trans top,
    thread.trans (gg.trans (g.trans before.thread)), change⟩, path, sail, change.stack before⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.heapWrite
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.publish

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
