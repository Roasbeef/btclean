import BtcLean.Impl.ISA.RV64.VerifySplitFinish

/-!
  # Reconstructing the RV64 locking call from protected reads

  The allocator may change memory outside the live regions.
  The second call uses its actual post-allocation memory for
  the locking bytes, loader bindings and saved state.

  Checked claims:
  * One common set of live regions suffices for the interpreter
    inputs and the subsequent verifier continuation.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

/-- The verifier keeps these constants and the import slot outside
the reusable private frame, independently of the two payload values. -/
structure SplitGaps (p : Permissions) (bias low : Word) : Prop where
  /-- The private frame permits interpreter spills. -/
  write : Span p.writable low 144
  /-- The inverse used in counting slots is outside the frame. -/
  inverse : DisjointRead low 144 (bias + coreRV64InverseThreeBase) coreRV64InverseThree.size
  /-- The allocator limit is outside the frame. -/
  maximum : DisjointRead low 144 (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size
  /-- The growth overflow constant is outside the frame. -/
  overflow : DisjointRead low 144 (bias + coreRV64VectorOverflowBase) coreRV64VectorOverflow.size
  /-- The memmove loader slot is outside the frame. -/
  slot : DisjointRead low 144 (bias + coreRV64MemmoveSlot) 8

/-- After returning from the first push, all data needed to run the
locking script and resume the verifier follow from the original layout
and the protected reads at the second call. -/
theorem SplitGaps.resumeToken {witness : List (List UInt8)}
    (gaps : SplitGaps p bias low)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (minimal : r 13 &&& 64 = 0) (plain : r 13 &&& 1 = 0)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (suffix : Suffix p live remaining m bias sp low guard r .none witness)
    (legacy : Legacy p live remaining m bias sp low guard r)
    (tables : PairTables p live m bias sp (r 15))
    (library : PairLibrary p live bias move sp (r 15) m token.data.length)
    (parse : Script.Token.read op tail = some (token, []))
    (bound : token.data.length ≤ 520)
    (check : ∀ heap, Locking p heap (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail) →
      Nonmatching p heap (r 11) (Slots (templateLow sp) sp (Protected live sp low (r 15))))
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (ptr : s.regs 18 = selected bias r) (bit : readLE s.mem (sp + 8) 8 = 0)
    (backup : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k) :
    Eval.Payload.Sequence.Context p live s.mem s.regs bias move (child sp) guard canary
      data stop (op :: tail) ∧
    Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary
      (selected bias r) r false witness.isEmpty false s := by
  have now := legacy.loaded loaded frames gaps.write keep
  have init := legacy.restore gaps.write copy.reserved.image suffix.key.2 env keep
  have pk := locking.protectedReads gaps.write ⟨object, reach, locking.object⟩
    ⟨script, apart, locking.script⟩ text suffix.cell keep
  have help := copy.protectedReads init gaps.write maximum gaps.inverse gaps.maximum keep
  have input := check s.mem pk
  exact ⟨setupLockingPush now frames init minimal pk readable script text maximum help
    (tables.protectedReads gaps.overflow keep) (library.protectedReads gaps.write gaps.slot keep)
    parse bound call,
    (suffix.disabled gaps.write keep).continuationWithStack now frames init pk input stack link
      ptr (bit.trans plain.symm) (fun _ _ _ => rfl) backup saved⟩

/-- A single nonempty locking push supplies both the caller resources
and the negative template checks required after EvalScript. -/
theorem SplitGaps.resume {witness : List (List UInt8)}
    (gaps : SplitGaps p bias low)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (minimal : r 13 &&& 64 = 0) (plain : r 13 &&& 1 = 0)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (suffix : Suffix p live remaining m bias sp low guard r .none witness)
    (legacy : Legacy p live remaining m bias sp low guard r)
    (tables : PairTables p live m bias sp (r 15))
    (library : PairLibrary p live bias move sp (r 15) m token.data.length)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (ptr : s.regs 18 = selected bias r) (bit : readLE s.mem (sp + 8) 8 = 0)
    (backup : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k) :
    Eval.Payload.Sequence.Context p live s.mem s.regs bias move (child sp) guard canary
      data stop (op :: tail) ∧
    Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary
      (selected bias r) r false witness.isEmpty false s :=
  gaps.resumeToken loaded frames env stack link minimal plain locking reach apart readable
    object script text maximum copy suffix legacy tables library parse bound
    (fun _ pk => pk.pair object script reach apart readable (.cons parse pos bound .nil))
    call ptr bit backup saved keep

end BtcLean.Impl.ISA.RV64.Verify
