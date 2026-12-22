import BtcLean.Impl.ISA.RV64.VerifyBackupComplete

/-!
  # The RV64 commitment reader and selected caller memory

  Observe the returned state's own active vector and code pointer.
  The saved verifier still has the witness cursor comparison and
  every byte of the checker and transaction from the same invocation.

  Checked claims:
  * The next reader sees the correct three vectors in order and the supplied flags.
  * The two stacks and digest scratch exclude all original caller input bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)
open KeyHash (Stacked HandlerHistory Continued PreservesCaller)

variable {left right : List UInt8} {empty : Bool}

omit supplied in
/-- After the linked depth test the cursor points to the commitment,
the charge is two and the signature, key and computed digest occupy
the first three slots of the four-slot array. -/
theorem Published.observed
    (run : Published flags hash left right ptr address array fresh s t out w) :
    w.pc = coreRV64EvalScriptBase + 372 ∧
    readLE w.mem (child sp + 208) 8 = 0x10000 + 2 ∧
    readLE w.mem (child sp + 72) 8 = 2 ∧
    readLE w.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    Core.Output.Header w.mem (sp + 56) array (array + 72) (array + 96) ∧
    Core.Output.Holds w.mem array ptr (ptr + word left.length) left ∧
    Core.Output.Holds w.mem (array + 24) address (address + word right.length) right ∧
    Core.Output.Holds w.mem (array + 48) (payload 2) (payload 2 + 20)
      (Hash160.hash160 right) := by
  obtain ⟨y, placed, _, pc, mem, ctrl, _⟩ := run.path
  obtain ⟨count, cursor, _, _, _, _, word, _⟩ := ctrl
  obtain ⟨_, _, _, header, slots, _⟩ := placed
  refine ⟨pc, cursor, count, word.trans (masks flags).1, ?_⟩
  rw [mem]
  have third := slots.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl, Hash160.hash160_length] at third
  exact ⟨header, slots.head, slots.tail.head, third⟩

omit supplied in
/-- A low caller read outside both stack frames and the heap has
exactly the same value after the digest replaces the duplicate. -/
theorem Published.external (run : Published flags hash left right ptr address array fresh s t out w)
    (done : DigestReturn flags left right ptr address array fresh t out)
    (fit : a.toNat + n ≤ 0x4000000) (low : a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat) :
    readLE w.mem a n = readLE t.mem a n := by
  obtain ⟨_, placed, _, _, mem, _⟩ := run.path
  have awayFrom {q : Word} {k : Nat}
      (span : q.toNat + k ≤ 2 ^ 64 ∧
        (0x7000 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000 ∨ 0x4000000 ≤ q.toNat)) :
      DisjointRead q k a n := away (by omega)
  rw [mem, placed.read (VerifySequenceFixture.keptRegion fit)
    (awayFrom (by decide)) (awayFrom (by decide))]
  exact done.frame _ _ (awayFrom (by decide)) (awayFrom (by decide))

omit supplied in
/-- The returned caller still contains the prior transaction and
checker object, including every byte of the input index. -/
theorem Published.transaction
    (run : Published flags hash left right ptr address array fresh s t out w)
    (done : DigestReturn flags left right ptr address array fresh t out) :
    Tokenizer.Keeps Core.Legacy.region t.mem w.mem := by
  intro a inside
  unfold Core.Legacy.region at inside
  have same := run.external (a := a) (n := 1) done (by omega) (by omega)
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- Reading the saved witness cursors after replacing the key
still tests the selected transaction input for witness emptiness. -/
theorem Published.witness
    (run : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (view : WitnessView permissions t.mem (s.regs 18) empty) :
    WitnessView permissions w.mem (s.regs 18) empty := by
  have ptr : s.regs 18 = 0x4900 := h.lock.witness
  rw [ptr] at view ⊢
  refine ⟨view.1, view.2.1, ?_⟩
  rw [run.external (a := 0x4900) (n := 8) done (by decide) (by decide),
    run.external (a := 0x4900 + 8) (n := 8) done (by decide) (by decide)]
  exact view.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
