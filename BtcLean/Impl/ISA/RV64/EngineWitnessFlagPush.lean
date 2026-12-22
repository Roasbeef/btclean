import BtcLean.Impl.ISA.RV64.EngineWitnessFlagNext

/-!
  # The flagged RV64 commitment push

  Step consumes the direct twenty-byte push at offset two and
  places its slice above the just-computed public-key digest.
  The remaining two bytes are EQUALVERIFY and CHECKSIG.

  Checked claims:
  * Both comparison operands and both original items are live.
  * The constructor fields survive the checked push.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead storeLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z w a b : State} {flags : Script.Flags}

/-- The original Step returns to its loop and consumes the fourth
stack item from the twenty-byte push in the selected locking script. -/
structure CommitmentPush (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s z w : State) : Prop where
  /-- The previous hash step returned and the loop invoked Step on the direct push. -/
  trace : ∃ mid a, Returns permissions z (· = mid) ∧ mid.pc = btcdRV64ExecuteLoopBase + 40 ∧
    mid.regs 10 = 0 ∧ mid.regs 11 = 0 ∧ mid.regs 12 = 0 ∧ CheckedTrace permissions mid a ∧
    PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript hash) 2 25 3 2 2 a ∧ CheckedTrace permissions a w
  /-- The push leaves four slots and reaches byte 23 of the locking script. -/
  after : PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
    (Script.payToPubKeyHashScript hash) 23 25 4 2 2 w
  /-- The digest and the original two unlocking items remain available. -/
  items : HashItems m w.mem sig signature key
  /-- The new top item names the locking script commitment. -/
  expected : PushItem permissions live m old (window 2) 0x9000 3 2 25 ⟨20, hash⟩ w.mem
  /-- The final two opcodes are EQUALVERIFY and CHECKSIG. -/
  tail : (Script.payToPubKeyHashScript hash).drop 23 = [136, 172]
  /-- The constructor fields and both script headers survive. -/
  fixed : LockFields (window 0) (window 1) s.mem w.mem

private theorem tokenFields {before after : Memory}
    (step : ReadEffects before after (base old) (window 0)) :
    LockFields (window 0) (window 1) before after := by
  intro addr n read
  have fixed : FixedRead (window 0) (window 1) addr n := .inl read
  refine step.keep (fixed.apart ?_ ?_) (fixed.apart ?_ ?_) fixed.away.2.1
  all_goals exact separate (by decide) (by decide) (by decide)

/-- On the same returned engine the checked commitment push preserves
the selected digest and reads the expected hash from the spent output. -/
theorem ReturnedHash.push (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) : ∃ w, CommitmentPush m sig hash signature key s z w := by
  obtain ⟨mid, a, ret, pc, no, nil, val, loop, ready, items, stored⟩ := run.advance built ok size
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
      success (DigestLayout.setupIn ok).1 images (DigestLayout.imageIn ok) ctx
      (DigestLayout.codeIn ok 26 rfl (by decide +kernel))
      (DigestLayout.codeIn ok 37 rfl (by decide +kernel))
      (readable (by decide)) clear stackClear frame array (by decide) small inside parses token
      (by dsimp only; decide) (by dsimp only; decide) (show hash.length ≤ 520 by omega)
  have next : 2 + (Script.Token.mk 20 hash).byteSize = 23 := by
    simp [Script.Token.byteSize, Script.Token.lengthFieldSize, size]
  rw [next] at done tail
  refine ⟨w, ⟨mid, a, ret, pc, no, nil, val, loop, ready, trace⟩, done,
    items.keep done.kept slots (items.digest.push effects after), item, tail.symm, ?_⟩
  obtain ⟨_, _, _, _, _, mem, _⟩ := after
  rw [mem]
  intro addr n read
  have fixed : FixedRead (window 0) (window 1) addr n := .inl read
  refine (afterPayload_read (fixedDispatch fixed) fixed.away.2.2.1 (fixed.apart ?_ ?_)
    _ _ _ _).trans (((tokenFields effects) _ _ read).trans ?_)
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  rw [stored, read.2.2.1.read_store]
  exact run.fixed _ _ read

/-- The checked ordinal update and EQUALVERIFY dispatch retain all
four slots, so bytewise equality means equality with the key's HASH160. -/
theorem CommitmentPush.operands (push : CommitmentPush m sig hash signature key s z w)
    (stored : a.mem = storeLE 8 w.mem (window 0 + 160) 3)
    (entry : AtEqualVerify permissions live m old (window 0) (window 2)
      0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript hash) 23 25 4 3 2 a b)
    (size : hash.length = 20) : HashOperands m b.mem sig hash signature key := by
  have frame := entry.2.2
  have digest : DigestAt a.mem key := by rw [stored]; exact push.items.digest.advance _
  have sep : DisjointRead (window 0) 440 (window 2) (24 * 1003) :=
    separate (by decide) (by decide) (by decide)
  have prior : PriorSlots (window 2) 4 w.mem b.mem := by
    intro j hj off bound
    refine (frame.previous j (by omega) off bound).trans ?_
    rw [stored]
    exact priorSlots_index sep (by decide : 4 ≤ 1003) _ _ j hj off bound
  have head := push.items.keep frame.kept
    (fun j hj => prior j (by omega)) (digest.enterEqual entry)
  have last := push.expected.keep prior (by decide) frame.kept
  have slot := last.1
  change SliceAt _ _ _ (word hash.length) _ at slot
  rw [size] at slot
  exact ⟨head, slot, last.2.1, DigestEqual.agrees size head.digest last.2.1⟩

/-- An ordinal update followed by a charged dispatch leaves every
fixed constructor field as it was before these two writes. -/
theorem chargeFields {bytes rest : List UInt8} {pos ordinal count : Nat} {token : Script.Token}
    (held : LockFields (window 0) (window 1) s.mem w.mem)
    (path : ReadPath permissions (base old) (window 0) 0x6000 0x9000 bytes pos 25
      ordinal count token rest a u)
    (stored : a.mem = storeLE 8 w.mem (window 0 + 160) (word ordinal))
    (mem : b.mem = hashMemory u.mem (dispatchBase old) (window 0) count) :
    LockFields (window 0) (window 1) s.mem b.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, details⟩ := path
  have effects := details.2.2.2.2.2.2.2.2.2.2
  rw [mem]
  intro addr n read
  have fixed : FixedRead (window 0) (window 1) addr n := .inl read
  refine (hashMemory_read (fixedDispatch fixed) fixed.away.2.2.2 _ _).trans
    (((tokenFields effects) _ _ read).trans ?_)
  rw [stored, read.2.2.1.read_store]
  exact held _ _ read

/-- Dispatching EQUALVERIFY preserves the constructor fields present
before the commitment push. -/
theorem CommitmentPush.locked (push : CommitmentPush m sig hash signature key s z w)
    (stored : a.mem = storeLE 8 w.mem (window 0 + 160) 3)
    (entry : AtEqualVerify permissions live m old (window 0) (window 2)
      0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript hash) 23 25 4 3 2 a b) :
    LockFields (window 0) (window 1) s.mem b.mem := by
  obtain ⟨⟨_, path, _, mem⟩, _⟩ := entry
  exact chargeFields push.fixed path stored mem

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
