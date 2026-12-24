import BtcLean.Impl.ISA.RV64.EngineWitnessFlagDup

/-!
  # RV64 dispatch to opcodeHash160 with the original flag word

  The public constructor and Execute prefix use one engine. The
  tokenizer, counter update and dispatch spills miss the fixed
  constructor fields, including the entire transaction header.

  Checked claims:
  * The charged second locking opcode calls the linked handler with
    the duplicate key above the original signature and key.
  * The call preserves the active flags and stripped transaction.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {flags : Script.Flags} {s t v : State}

/-- Execute consumed the two pushes and OP_DUP, then reached the
actual HASH160 call without changing any of the three live payloads. -/
structure Dispatched (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s t v : State) : Prop where
  /-- The public call on the returned engine reaches the post-DUP Step. -/
  start : Duplicated m sig hash signature key s t
  /-- Checked steps lead to the handler entry. -/
  trace : CheckedTrace permissions t v
  /-- The charged opcode called the linked hash handler. -/
  call : AtHash permissions live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
    (Script.payToPubKeyHashScript hash) 1 25 3 1 1 t v
  /-- The original signature occupies slot zero. -/
  signatureItem : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature v.mem
  /-- The original key occupies slot one. -/
  keyItem : PushItem permissions live m old (window 2) 0xc000 1
    signature.byteSize sig.length key v.mem
  /-- Slot two is a second reference to the original key. -/
  copy : PushItem permissions live m old (window 2) 0xc000 2 signature.byteSize sig.length key v.mem
  /-- The engine, script headers and reset separator remain available. -/
  fixed : Locked (window 0) (window 1) s.mem v.mem

private theorem locked (start : Locked (window 0) (window 1) s.mem t.mem)
    (call : AtHash permissions live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript hash) 1 25 3 1 1 t v) :
    Locked (window 0) (window 1) s.mem v.mem := by
  obtain ⟨u, path, _, mem⟩ := call.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, details⟩ := path
  have effects := details.2.2.2.2.2.2.2.2.2.2
  rw [mem]
  apply start.after
  intro a n read
  have stack : DisjointRead (base old) 296 a n :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  have link : DisjointRead (Next.frame (base old)) 8 a n :=
    read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  exact (hashMemory_read (KeyHash.fixedDispatch read) read.away.2.2.2 _ _).trans
    (effects.keep stack link read.away.2.1)

/-- The post-DUP Step charges the next opcode and reaches the linked
HASH160 handler with all three payloads and the same constructor fields. -/
theorem Duplicated.dispatch (path : Duplicated m sig hash signature key s t)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ v, Dispatched m sig hash signature key s t v := by
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn ok) (keyHashParses size) short
  rw [keyHashLength size] at second
  unfold Constructed at built
  have clear := (objectsClear built apart).1
  obtain ⟨_, frame, array, _⟩ := Split.callsAt _ _ _ _ _ built
  obtain ⟨_, _, _, _, success⟩ := built
  obtain ⟨_, _, _, _, _, ready, first, top, copy, fixed⟩ := id path
  obtain ⟨v, run, call⟩ :=
    PushReady.hash (r := registers flags i (Script.payToPubKeyHashScript hash))
      (capacity := word 25) ready (.inr rfl) (.of success) (DigestLayout.setupIn ok).1
      (execution ok) (DigestLayout.imageIn ok) second
      (DigestLayout.codeIn ok 26 rfl (by decide +kernel))
      (DigestLayout.codeIn ok 37 rfl (by decide +kernel))
      (readable (by decide)) clear stackClear frame array (by decide) (by decide) short
      (by rw [keyHashLength size]; decide) (by simp [keyHashEncoding size])
  exact ⟨v, path, run, call, first.keep call.previous (by decide) call.kept,
    top.keep call.previous (by decide) call.kept, copy.keep call.previous (by decide) call.kept,
    locked fixed call⟩

/-- The hash handler can read the original consensus flags and
transaction from the receiver passed by its actual caller. -/
theorem Dispatched.view (path : Dispatched m sig hash signature key s t v)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s) :
    ConstructorView m v.mem flags i :=
  built.view.after path.fixed.1

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
