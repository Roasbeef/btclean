import BtcLean.Impl.ISA.RV64.VerifyPairEntry

/-!
  # Calling the RV64 locking interpreter and testing its top item

  The unlocking interpreter has left a null stack. Two successful
  pushes install the copied items in order, using the original
  reader and helper code. The verifier checks the top item on
  return, before testing any template or witness condition.

  Checked claims:
  * The linked locking call executes both pushes and returns true.
  * The verifier reaches the truth branch given by castToBool of
    the second payload while retaining both stack slots.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer)

set_option maxRecDepth 65536

variable {p : Permissions} {live remaining : Word → Prop} {response : State → Option State}
  {base eval bias fn move sp low guard canary data stop ptr dest array addr a : Word}
  {m : Memory} {r regs : Nat → Word} {s t u : State} {n k : Nat}
  {op next : UInt8} {token item : Script.Token} {tail rest bytes payload : List UInt8}

/-- From the actual locking call and the verifier's protected input,
the checked interpreter returns with two complete stack items and
a recorded reader release at the larger payload length. -/
theorem startPair
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (minimal : r 13 &&& 64 = 0)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (space : child sp = low + 144) (reach : DisjointRead low 144 (r 11) 32)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (tables : PairTables p live m bias sp (r 15))
    (lib : PushLibrary p live response bias move sp (r 15) m token.data.length)
    (library : PairLibrary p live bias move sp (r 15) m item.data.length)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (intact : Intact r sp canary m s.mem)
    (heap : PairHeap p live response (bias + coreRV64EvalScriptBase) move sp data stop
      token item s) :
    ∃ ptr dest array addr t, PairPushed p live response (bias + coreRV64EvalScriptBase)
      move sp ptr dest array addr token.data item.data s t := by
  have prog := locking.program loaded frames env call intact.1
  have inputs := copy.inputs env call intact
  have reader := copy.reader (s := s) text script intact.1
  have small := pairLength parse bound readNext limit
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have policy : s.regs 12 &&& 64 = 0 := by rw [call.2.2.2.2.1, minimal]
  have table : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size := by
    rw [(Eval.copyTarget bias).1]
    rw [← (StackCopy.addresses bias).2.1] at maximum
    exact maximum
  obtain ⟨first, alloc, growth, calls, cleanup⟩ := heap
  have dst := call.2.2.1
  have input := call.2.2.2.1
  have result := Eval.Payload.returns_pair prog reader inputs table readable small policy
    parse pos bound readNext positive limit (by rw [entry]; exact first)
    (by rw [entry]; exact alloc) (lib.after call intact.1)
    (by rw [input]; exact object)
    (by rw [input, Eval.Numeric.readerBase space]; exact reach.storeField 32 112 (by decide))
    (by rw [dst, input]; exact locking.object.1.storeField 56 24 (by decide))
    (by rw [dst]; exact locking.script.1.storeField 56 24 (by decide))
    (by rw [entry]; exact growth) (tables.after copy call intact.1)
    (library.after call intact.1) calls (by rw [entry]; exact cleanup)
  obtain ⟨_, ptr, dest, array, addr, v, back, start, released, before, t, trace, ret, step,
    post⟩ := result
  rw [entry] at start
  exact ⟨ptr, dest, array, addr, t, ⟨v, back, before, start, released, trace, ret, step⟩, post⟩

/-- The checked locking-script return and top scan select the
second payload's truth value and preserve both stack items at
the corresponding verifier branch. -/
theorem pairTest {witness : Word} {enabled empty p2sh : Bool}
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (minimal : r 13 &&& 64 = 0)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (space : child sp = low + 144) (reach : DisjointRead low 144 (r 11) 32)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (tables : PairTables p live m bias sp (r 15))
    (lib : PushLibrary p live response bias move sp (r 15) m token.data.length)
    (library : PairLibrary p live bias move sp (r 15) m item.data.length)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (intact : Intact r sp canary m s.mem)
    (heap : PairHeap p live response (bias + coreRV64EvalScriptBase) move sp data stop
      token item s)
    (resume : Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s) :
    ∃ ptr dest array addr t u,
      PairPushed p live response (bias + coreRV64EvalScriptBase) move sp ptr dest array addr
        token.data item.data s t ∧
      CheckedTrace p t u ∧ TopChoice (bias + coreRV64VerifyScriptBase) sp guard r s.regs t.mem
        (Script.castToBool item.data) u := by
  obtain ⟨ptr, dest, array, addr, t, run⟩ :=
    startPair loaded frames env minimal locking space reach readable object script text
      maximum copy tables lib library parse pos bound readNext positive limit call intact heap
  obtain ⟨mapped, ex, reserve⟩ := truthPrefix resume.tests.code resume.keep.verifier
  obtain ⟨u, scan, choice⟩ :=
    run.test call limit resume.tests.frame.1 resume.tests.align
      (run.mapped copy.copy.write mapped ex reserve) ex
  exact ⟨ptr, dest, array, addr, t, u, run, scan, choice⟩

end BtcLean.Impl.ISA.RV64.Verify
