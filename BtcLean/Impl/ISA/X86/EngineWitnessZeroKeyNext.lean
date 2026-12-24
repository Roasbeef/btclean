import BtcLean.Impl.ISA.X86.EngineWitnessFlagNext
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSeparator
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyHashBack

/-!
  # The x86-64 locking script resumes after hashing the empty item

  The measured DUP and hash calls account for every engine write.
  Both the locking cursor and zero code separator therefore follow
  from the same caller which supplied the two original pushes.

  Checked claims:
  * Both script slices are parsed and installed with their exact sizes.
  * The hash return restores the locking cursor after its first two
    opcodes with the original flags and no code separator.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m first second third : Memory} {s u z : State} {flags : Script.Flags}

/-- Both installed scripts have the representation required by the
next Step, including the empty second payload. -/
theorem installedInputsZeroKey
    (unlock : ZeroKeyPush sig signature op) (size : hash.length = 20)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig ∧
      ParseInput permissions live m old 0x6000 0x9000 (word 25)
        (Script.payToPubKeyHashScript hash) := by
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) unlock.parses (unlock.length.trans (by decide))
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn ok) (keyHashParses size) ((keyHashLength size).le.trans (by decide))
  rw [keyHashLength size] at second
  exact ⟨first, second⟩

/-- The actual flagged dispatch determines every non-depth engine
read at the Step continuation after all three linked returns. -/
theorem ReturnedZeroKeyHash.origin
    (run : ReturnedZeroKeyHash m sig hash signature op s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s) :
    HashOriginWith m i (btcdFlagArgument flags) sig hash z.mem := by
  obtain ⟨t, _, _, _, entered, sha⟩ := run.start.path
  obtain ⟨v, w, _, _, check, _, call⟩ := entered.dispatch.call
  have before := entered.call.upper.trans sha.upper
  refine ⟨s, t, v, w, built, check, ?_⟩
  intro off n fits excluded
  have depth : DisjointRead (window 0 + 296) 8 (window 0 + off) n :=
    DisjointRead.atOffsets _ excluded
  have slot : DisjointRead (StackPush.slot (window 2) 2) 24 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have inRange : RV64.Span (prior 4) (window 0) 440 := priorSpan (by decide)
  have scratch : DisjointRead 0x7000 hashScratch (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have saved := call.engine off.toNat n fits
  simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at saved
  have data : RV64.Span (prior 4) (window 0 + off) n :=
    by simpa using inRange.field off.toNat n fits
  have area : DisjointRead 0x7000 hashScratch (window 0 + off) n :=
    by simpa using scratch.field off.toNat n fits
  exact (run.held _ _ data area depth (by simpa using slot.field off.toNat n fits)).trans
    ((before _ _ data area).trans
      ((entered.request.keep (by simpa using frameApart.field off.toNat n fits) depth).trans saved))

/-- The constructor supplies the real access windows. The checked
handler preserves the next locking cursor at byte two. -/
theorem ReturnedZeroKeyHash.context
    (run : ReturnedZeroKeyHash m sig hash signature op s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript hash)) :
    NextLock z.mem (Script.payToPubKeyHashScript hash) :=
  (run.origin built).restore run.stack.kept (DigestLayout.setupIn ok)
    (DigestLayout.executeCodeIn ok) (DigestLayout.parserIn ok) ctx

/-- The measured digest path preserves the zero code separator,
including across all three service calls and publication of the digest. -/
theorem ReturnedZeroKeyHash.reset
    (run : ReturnedZeroKeyHash m sig hash signature op s u first second third z) :
    readLE z.mem (window 0 + 168) 8 = 0 := by
  obtain ⟨_, _, _, y, start, call⟩ := run.start.path
  have writes : Scan.Framed y.mem u.mem hashFrame 448 := by
    rw [call.memory]
    exact shaStores_framed _ _ _ _
  have kept : readLE u.mem (window 0 + 168) 8 = 0 :=
    (writes _ _ (separate (by decide) (by decide) (by decide))).trans start.reset
  have fixed : FixedRead (window 0 + 168) 8 := .inr ⟨rfl, rfl⟩
  have range : RV64.Span (prior 4) (window 0 + 168) 8 :=
    fixed.held (priorSpan (by decide)) (priorSpan (by decide))
  exact (run.held _ _ range (separate (by decide) (by decide) (by decide))
    fixed.dup.2.2.2.2.2.1 (separate (by decide) (by decide) (by decide))).trans kept

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
