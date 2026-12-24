import BtcLean.Impl.ISA.RV64.VerifyZeroKeyConsume
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDerReturned
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyShape
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceNull

/-!
  # Tracing the RV64 signature helper beside an empty key

  The helper pushes the signature, removes that push from the script code
  and tests its encoding. An external push adds one allocation, one header
  copy and one release. The empty key adds no copy at all.

  Checked claims:
  * From its entry to the encoding test the helper runs checked
    instructions, zero-count moves and the services of an external push.
  * Both answers of the encoding test, and the checker's zero for the
    empty key, are checked returns.
  * The DER failure unwinds through releases the common service answers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v b y call site failed final out result : State} {hash signature key xs : List UInt8}
  {ptr address array data : Word} {r : Nat → Word} {flags : Script.Flags} {empty : Bool}
  {ctx : KeyHash.LoopFrame}

/-- An insertion is one zero-count move and a checked return. -/
theorem ZeroKeyTrace.inserted {k : Word} (h : KeyHash.Inserted k s t) : ZeroKeyTrace s t := by
  obtain ⟨_, move, ret⟩ := h.path
  exact .trans (.zeroMove move) (.ret ret)

/-- The length bytes after a PUSHDATA marker are inserted or moved into place. -/
theorem ZeroKeyTrace.header {n : Nat} (h : KeyHash.HeaderSteps n s t) : ZeroKeyTrace s t := by
  unfold KeyHash.HeaderSteps KeyHash.byWidth at h
  split at h
  · subst h
    exact .block .refl
  split at h
  · obtain ⟨_, run, more⟩ := h
    exact .trans (.block run) (.inserted more)
  obtain ⟨_, move, run⟩ := h
  exact .trans (.zeroMove move) (.block run)

/-- Growth to external storage takes one malloc and one header copy. -/
theorem ZeroKeyTrace.grew {keep : Word → Prop} {width cap : Nat}
    (h : KeyHash.Grew keep width cap s t) : ZeroKeyTrace s t := by
  obtain ⟨_, _, alloc, copy, ret, _⟩ := h.path
  obtain ⟨_, start, _, run, pc, link, _, _, _, reply, _⟩ := alloc.path
  obtain ⟨_, next, _, steps, at', back, _, _, _, _, _, _, _, _, _, _, answer, _⟩ := copy.path
  exact .trans (.block (start.trans run))
    (.trans (.signature (.inl ⟨pc, link⟩) (zeroKeyReply_of_pc (by rw [pc]; decide) reply))
      (.trans (.block (next.trans steps))
        (.trans (.signature (.inr (.inl ⟨at', back⟩))
          (zeroKeyReply_of_pc (by rw [at']; decide) answer)) (.ret ret))))

/-- The payload copy is preceded by the move of its empty suffix. -/
theorem ZeroKeyTrace.payload {dst : Word} {count n : Nat}
    (ready : KeyHash.PayloadReady r ptr dst n s t)
    (written : KeyHash.PayloadWritten r ptr dst count n t u) : ZeroKeyTrace s u :=
  .trans (.zeroMove ready.call) (.ret written.path)

/-- The builder returns the complete signature push from its helper's entry. -/
theorem ZeroKeyTrace.push
    (h : KeyHash.BuiltPush hash signature key ptr address array data s t b out ctx) :
    ZeroKeyTrace t out := by
  obtain ⟨_, _, _, _, inserted, marked, head, branch, tail⟩ := h.path
  have start := h.built.trace.checked (by simp [KeyHash.keyHashScript, h.size])
  refine .trans (.block (start.trans inserted.trace)) (.trans (.inserted marked.inserted)
    (.trans (.header head.path) (.trans (.block branch.trace) ?_)))
  rcases tail with ⟨_, _, _, ready, written⟩ | ⟨_, _, _, _, _, grown, ready, written⟩
  · exact .payload ready written
  obtain ⟨_, _, run, _, _, grew⟩ := grown
  exact .trans (.block run) (.trans (.grew grew) (.payload ready written))

/-- The scan's result is released only when the push was external. -/
theorem ZeroKeyTrace.cleaned {n : Nat} {bits : Word}
    (h : KeyHash.Cleaned array data n s t bits) : ZeroKeyTrace s t := by
  have path := h.path
  split at path
  · exact .block path.2
  obtain ⟨_, _, run, _, _, steps, pc, link, _, _, _, _, reply, _, _, last⟩ := path
  exact .trans (.block (run.trans steps)) (.trans (.signature (.inr (.inr ⟨pc, link⟩))
    (zeroKeyReply_of_pc (by rw [pc]; decide) reply)) (.block last))

/-- The helper's entry and its signature encoding test share one trace. -/
theorem ZeroKeyTrace.encoding
    (h : KeyHash.AtEncoding hash signature key ptr address array s t u ctx) :
    ZeroKeyTrace t u := by
  obtain ⟨_, _, _, _, _, built, invoked, deleted, clean⟩ := h.path
  obtain ⟨_, scan, ret⟩ := deleted.path
  exact .trans (.push built) (.trans (.block invoked.trace) (.trans (.deleteSteps scan)
    (.trans (.ret ret) (.cleaned clean))))

/-- The encoding call runs without any service. -/
theorem ZeroKeyTrace.called
    (h : KeyHash.Bip66.Called flags hash xs key ptr address array r s t) : ZeroKeyTrace s t := by
  obtain ⟨_, run, _, _, _, _, _, _, ret, _⟩ := h.path
  exact .trans (.block run) (.ret ret)

/-- An admitted signature leads through the key encoding test to the checker. -/
theorem ZeroKeyTrace.entered
    (h : KeyHash.Bip66.EnteredChecker flags hash xs key ptr address array r s t) :
    ZeroKeyTrace s t := by
  obtain ⟨_, accepted, last, _⟩ := h.path
  obtain ⟨_, _, called, _, run, _, _, _, _, _, _, ret, _⟩ := accepted.path
  exact .trans (.called called) (.trans (.block run) (.trans (.ret ret) (.block last)))

/-- A rejected signature returns from the helper after the failed test. -/
theorem ZeroKeyTrace.rejected
    (h : KeyHash.Bip66.Rejected flags hash xs key ptr address array r s t) :
    ZeroKeyTrace s t := by
  obtain ⟨_, called, _, ret, _⟩ := h.path
  exact .trans (.called called) (.ret ret)

/-- The checker rejects the empty key and the helper publishes false. -/
theorem ZeroKeyShape.steps (h : ZeroKeyShape flags hash xs s call site v empty final) :
    ZeroKeyTrace site final := by
  obtain ⟨_, ret, _, _, back⟩ := h.trace
  exact .trans (.entered h.entered) (.trans (.ret ret) (.ret back.path))

/-- EvalScript releases its reader before it returns the DER error. -/
theorem ZeroKeyDerExit.trace (h : ZeroKeyDerExit flags hash xs s failed out) :
    ZeroKeyTrace failed out := by
  obtain ⟨⟨_, _, run, _, release, ret⟩, _⟩ := h
  exact .trans (.block run) (.trans (.operand release) (.ret ret))

/-- VerifyScript destroys both stacks before its false return. -/
theorem ZeroKeyDerReturned.trace (h : ZeroKeyDerReturned flags xs out result) :
    ZeroKeyTrace out result := by
  obtain ⟨_, _, unwind, drop, ret, _⟩ := h
  exact .trans unwind.trace (.trans (.stack drop) (.ret ret))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
