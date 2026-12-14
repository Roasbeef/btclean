import BtcLean.Impl.ISA.RV64.EngineWitnessHashItems

/-!
  # The next RV64 Step after the HASH160 limit check

  Checked claims:
  * With three items the checked depth test succeeds and Step
    returns false and nil to the loop.
  * The actual next call to Step has cursor two, opcode index two,
    charge two and the same three stack items.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q z : State} {x : Word}


/-- The next call to Step keeps the original constructor, the saved
controls, the explicit intermediate return and all three items. -/
def ReadyHash (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (t z : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  (∃ mid, Returns permissions t (· = mid) ∧
    mid.pc = btcdRV64ExecuteLoopBase + 40 ∧ mid.regs 10 = 0 ∧
    mid.regs 11 = 0 ∧ mid.regs 12 = 0 ∧ CheckedTrace permissions mid z) ∧
  PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1 pk 2 25 3 2 2 z ∧
  HashItems m z.mem sig signature key ∧
  ∃ start, Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
      (Split.regs i pk) m 0xc000 (word sig.length) (word sig.length) start ∧
    PushControl (window 0) start.mem z.mem

/-- Resuming Step increments the locking opcode index without
writing to any other memory. -/
theorem AfterPublication.advanceStore (post : AfterPublication m i sig h signature key c t)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ z, ReadyHash m i sig h signature key t z ∧
      z.mem = storeLE 8 t.mem (window 0 + 160) 2 := by
  obtain ⟨_, stack, after, q, origin, kept⟩ := post
  obtain ⟨start, _, _, ret, _, _, _, _, _, _, _, _, _, _, control, _⟩ := origin
  have clear := (objectsClear ret apart).1
  have oldRet := ret
  obtain ⟨_, _, _, _, success⟩ := ret
  have engine := (returnedFrame success).engine
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨before, mid, path, jump, last, pc, _, _, no, nil, val, stored,
      z, run, same, ready⟩ :=
    after.nextStep ctx env images image engine clear small (by rw [keyHashLength size]; decide)
      (by decide)
  have sep : DisjointRead (window 0) 440 (window 2) (24 * 1003) :=
    separate (by decide) (by decide) (by decide)
  refine ⟨z, ?_, same.trans stored⟩
  refine ⟨⟨mid, ⟨before, mid, path, jump, last, rfl⟩, pc, no, nil, val, run⟩,
    ready, stack.items.keep ready.kept ?_ ?_, start, oldRet,
    (control.trans kept.control).trans ?_⟩
  · rw [same, stored]
    exact priorSlots_index sep (by decide) _ _
  · rw [same, stored]
    exact stack.items.digest.advance _
  rw [same, stored]
  exact PushControl.ordinalStore ..

/-- Three main-stack items and an empty alternate stack pass the limit
test and the unfinished script causes the real next Step call. -/
theorem AfterPublication.advance (post : AfterPublication m i sig h signature key c t)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    ∃ z, ReadyHash m i sig h signature key t z := by
  obtain ⟨z, ready, _⟩ := post.advanceStore env images image ctx size
  exact ⟨z, ready⟩

/-- For each admitted primitive response the handler returns and
the interpreter calls Step at the expected-hash push. -/
def HashReadyIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  HashThroughIn m i sig h signature key fun c =>
    ∃ t z, AfterPublication m i sig h signature key c t ∧ ReadyHash m i sig h signature key t z

/-- The same checkpoint in the original zero-filled caller. -/
def HashReady (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  HashReadyIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The same ordered layout supplies all three loop images and the
complete byte-level parser input for the locking script. -/
theorem lockingContextIn {initial : Memory} (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    let pk := Script.payToPubKeyHashScript h
    let m := initial
    Images permissions live old m ∧
      ParseInput permissions live m old 0x6000 0x9000 (word 25) pk := by
  let pk := Script.payToPubKeyHashScript h
  have small : pk.length ≤ 10000 := (keyHashLength size).le.trans (by decide)
  have images : Images permissions live old initial :=
    ⟨DigestLayout.reloadIn ok 29 rfl (text 27 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 30 rfl (text 28 rfl (by decide +kernel)),
      DigestLayout.reloadIn ok 28 rfl (text 26 rfl (by decide +kernel))⟩
  have ctx := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn ok) (keyHashParses size) small
  rw [keyHashLength size] at ctx
  exact ⟨images, ctx⟩

/-- The original caller specializes this path to its initial memory. -/
theorem lockingContext (size : h.length = 20)
    (ok : Segment.ordered 0
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true) :
    let pk := Script.payToPubKeyHashScript h
    let m := DigestLayout.memory i count sig pk
    Images permissions live old m ∧
      ParseInput permissions live m old 0x6000 0x9000 (word 25) pk :=
  lockingContextIn size (.stock ok)

/-- The selected caller enters Step again at the locking script's byte
two with the original signature, key and its computed hash. -/
theorem hashReadyIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    HashReadyIn initial i sig h signature key := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  apply HashThroughIn.continueWith (hashStepIn valid fit unlock size ok)
  rintro _ _ _ _ ⟨t, post⟩
  obtain ⟨z, step⟩ :=
    post.advance (DigestLayout.setupIn ok).1 images (DigestLayout.imageIn ok) ctx size
  exact ⟨t, z, post, step⟩

/-- The original caller specializes this path to its initial memory. -/
theorem hashReady (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashReady i count sig h signature key :=
  hashReadyIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
