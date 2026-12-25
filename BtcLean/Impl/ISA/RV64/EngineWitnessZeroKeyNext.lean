import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyHashBack
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagNext
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagPush

/-!
  # The RV64 locking commitment after an empty public key

  The completed hash supplies the same stack and handler guarantees
  as any other key. The literal still comes from the locking script.

  Checked claims:
  * The constructor fields and zero code separator survive the hash.
  * The next Step places the original twenty bytes above HASH160 of
    the empty item and leaves EQUALVERIFY and CHECKSIG unread.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead storeLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m first second third : Memory} {s u z w a b : State} {flags : Script.Flags}

/-- The measured digest path preserves the zero code separator,
including across all three service calls and publication of the digest. -/
theorem ReturnedZeroKeyHash.reset
    (run : ReturnedZeroKeyHash m sig hash signature op s u first second third z) :
    readLE z.mem (window 0 + 168) 8 = 0 := by
  obtain ⟨_, _, _, y, start, call⟩ := run.start.path
  have writes : Scan.Framed y.mem u.mem (hashBase old) 296 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have kept : readLE u.mem (window 0 + 168) 8 = 0 :=
    (writes _ _ (separate (by decide) (by decide) (by decide))).trans start.fixed.2
  have fixed : FixedRead (window 0) (window 1) (window 0 + 168) 8 := .inr ⟨rfl, rfl⟩
  exact (run.held _ _ (fixedSpan fixed) (separate (by decide) (by decide) (by decide))
    fixed.away.2.2.1).trans kept

/-- The checked push retains both unlocking slots and the computed
digest, with the locking commitment in the fourth slot. -/
theorem ReturnedZeroKeyHash.push
    (run : ReturnedZeroKeyHash m sig hash signature op s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) : ∃ w, CommitmentPush m sig hash signature ⟨op, []⟩ s z w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, back⟩ := run.path
  obtain ⟨mid, a, ret, pc, no, nil, val, loop, ready, items, stored⟩ :=
    advanceHashStack run.stack (hashReturnContext run.start.path run.held run.stack back ok)
      built ok size
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  unfold Constructed at built
  have clear := (objectsClear built apart).1
  obtain ⟨_, frame, array, _⟩ := Split.callsAt _ _ _ _ _ built
  obtain ⟨_, _, _, _, success⟩ := built
  obtain ⟨inside, parses, token⟩ := expectedRead size
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨tail, _, w, trace, done, item, slots, _, _, effects, after⟩ :=
    PushReady.pushEffects (r := registers flags i (Script.payToPubKeyHashScript hash))
      (capacity := word 25) (token := ⟨20, hash⟩) ready (.inr rfl)
      (.of success) (DigestLayout.setupIn ok).1 images (DigestLayout.imageIn ok) ctx
      (DigestLayout.codeIn ok 26 rfl (by decide +kernel))
      (DigestLayout.codeIn ok 37 rfl (by decide +kernel))
      (readable (by decide)) clear stackClear frame array (by decide) small inside parses token
      (by dsimp only; decide) (by dsimp only; decide) (show hash.length ≤ 520 by omega)
  have next : 2 + (Script.Token.mk 20 hash).byteSize = 23 := by
    simp [Script.Token.byteSize, Script.Token.lengthFieldSize, size]
  rw [next] at done tail
  have digest := items.digest.push effects after
  obtain ⟨_, _, _, _, _, mem, _⟩ := after
  have locked : Locked (window 0) (window 1) s.mem w.mem := by
    rw [mem]
    apply Locked.after (show Locked (window 0) (window 1) s.mem z.mem from ⟨run.fixed, run.reset⟩)
    intro addr n fixed
    refine (afterPayload_read (fixedDispatch fixed) fixed.away.2.2.1 (fixed.apart ?_ ?_)
      _ _ _ _).trans ((tokenRead effects _ _ fixed).trans ?_)
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    rw [stored, fixed.away.1.read_store]
  refine ⟨w, ⟨mid, a, ret, pc, no, nil, val, loop, ready, trace⟩, done,
    items.keep done.kept slots digest, item, tail.symm,
    locked.1, locked.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
