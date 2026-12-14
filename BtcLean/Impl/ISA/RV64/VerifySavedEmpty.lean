import BtcLean.Impl.ISA.RV64.VerifySavedSpend
import BtcLean.Impl.ISA.Spend.SavedEmpty

/-!
  # RV64 VerifyScript with a saved number and an empty locking script

  The selected scriptSig pushes one positive constant. With P2SH
  enabled Core makes a deep copy of the stack. Both stacks survive
  the empty locking script and the subsequent template tests.

  Checked claims:
  * The linked second EvalScript preserves both vectors and numbers.
  * Under the explicit allocation, fill and sized delete contracts,
    VerifyScript returns the independent selected-input verdict, reports
    the optional status and restores the caller's protected ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst ptr : Word} {n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s : State}
  {flags : Script.Flags} {remaining : Word → Prop}

/-- Evaluation of the empty locking script preserves the positive
number in each of the original and saved stacks. -/
theorem evaluateSavedEmpty
    (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (locking : EmptyScript p m sp (r 15) (r 11))
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (bit : readLE s.mem (sp + 8) 8 = 1)
    (saved : Saved s.mem sp canary r)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (vec : StackMove.Allocation (sourceLive live buf fresh) p dst)
    (alloc : Number.Allocation (vectorLive live buf fresh dst) p ptr)
    (both : SavedNumber sp buf fresh dst ptr n s.mem)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k) :
    CheckedArrives p s (fun t =>
      t.pc = bias + coreRV64VerifyScriptBase + 328 ∧ t.regs 10 = 1 ∧
      t.regs 26 = sp + 56 ∧ t.regs 18 = s.regs 18 ∧ Live r sp guard t.regs ∧
      readLE t.mem (sp + 8) 8 = 1 ∧ Saved t.mem sp canary r ∧
      SavedNumber sp buf fresh dst ptr n t.mem ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE t.mem a k = readLE m a k) := by
  have ctx := (h.loaded loaded frames num.number.write keep).context frames
  have warm := h.environment num env keep
  have pk := locking.protectedSize (keep _ _ h.length)
  obtain ⟨u, trace, chosen, pc, yes, main, args, flag, changed, words, stable⟩ :=
    evaluateKeeping ctx warm call pk saved (by decide) (by decide)
  have frame := h.frame.mono h.subset
  have front := numberOutside num frame (fun _ x => x) byte
  have elem := numberOutside num frame (fun _ x => .inl x) item
  have rear := numberOutside num frame (fun _ x => .inl (.inl x)) vec
  have target := numberOutside num frame (fun _ x => .inl (.inl (.inl x))) alloc
  unfold Keeps at words
  refine ⟨u, trace, pc, yes, main, chosen, args, flag.trans bit, stable,
    ⟨?_, ?_, changed.number elem front pos bound both.2.2.1,
      changed.number rear target pos bound both.2.2.2⟩, ?_⟩
  · simpa (disch := decide) only [Output.Header, BitVec.add_assoc, words] using both.1
  · simpa (disch := decide) only [Output.Header, BitVec.add_assoc, words] using both.2.1
  · intro a k ok
    exact (changed a k ok.2.2).trans (keep a k ok)

/-- With P2SH enabled the verifier returns scriptCheck for a
positive constant in scriptSig and an empty locking script. It
reports success or an unexpected witness and restores the caller
after all four sized delete calls. -/
theorem returns_savedEmpty {input : TxIn} {coin : Coin} {coins : List Coin} {tx : Tx} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (picked : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (pkScript : coin.output.scriptPubKey.code.val = [])
    (sig : input.scriptSig.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop input.scriptSig.code.val)
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (readable : Span p.readable data 1)
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (locking : EmptyScript p m sp (r 15) (r 11))
    (link : r 1 &&& ~~~1 = r 1)
    (suffix : Suffix p live remaining m bias sp low guard r flags (tx.inputWitness i))
    (onFlag : flags.p2sh = true)
    (heap : UnlockHeap p live fn response bias sp low guard r m)
    (copy : CopyVectorRuntime p live response bias fn sp low r m)
    (payload : CopyByteRuntime p live response bias fn sp low r m)
    (release : ReleaseBothInput p live remaining fn response bias sp low r m) :
    ∃ s t u v w z buf fresh dst ptr,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      Unlocked live bias sp low guard canary r m input.scriptSig.code.val buf fresh t ∧
      ViaNew p (betweenCalls (sourceLive live buf fresh) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 748)
        sp 24 dst t u ∧ StackMove.Allocation (sourceLive live buf fresh) p dst ∧
      ViaNew p (betweenCalls (vectorLive live buf fresh dst) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 772)
        sp 1 ptr u v ∧ Number.Allocation (vectorLive live buf fresh dst) p ptr ∧
      Memset.Via p fn response [sp + 345, sp + 386] v w ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 w ∧
      CheckedTrace p w z ∧
      Decision (bias + coreRV64VerifyScriptBase) sp guard r z.mem
        (Script.scriptCheck flags coins i tx) z ∧
      ThroughBoth p remaining response (bias + coreRV64VerifyScriptBase) sp buf fresh dst ptr z
        (Returned r remaining m sp low (Script.scriptCheck flags coins i tx)
          (finalCode (Script.scriptCheck flags coins i tx))) := by
  have enabled := suffix.bit
  rw [onFlag, ite_eq_left rfl] at enabled
  have frame := h.frame.mono h.subset
  have body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size := by
    simpa using (h.verifier.mono h.subset).field 0 verdictCode.size (by decide)
  obtain ⟨s, t, u, v, buf, fresh, dst, ptr, path, first, run, done, unlocked, vector, vec,
      copied, alloc, resume⟩ :=
    saveNumber (count := 0) (input := input) (op := op) sig (by decide) pos bound opcode
      loaded frames env runtime ready stack off
      unlock apart readable read frame num body enabled heap copy payload
  have ⟨_, _, _, byte, item, _⟩ := done
  obtain ⟨bodyText, stub⟩ := h.prefix (loaded.context frames) num.number.write
  obtain ⟨w, fills, call, chosen, bit, saved, both, kept⟩ :=
    passSavedNumber num frame pos bound (loaded.context frames) bodyText stub h.slot runtime
      byte item vec alloc resume
  obtain ⟨mid, trace, pc, yes, _, key, args, flag, stable, result, reads⟩ :=
    evaluateSavedEmpty pos bound loaded frames env locking num h call bit saved
      byte item vec alloc both kept
  have miss : Nonmatching p m (r 11)
      (Slots (templateLow sp) sp (Protected live sp low (r 15))) := by
    apply Or.inl
    rcases locking.1.2.2 with raw | ⟨raw, _⟩ <;> rw [raw] <;> simp [ShortSize]
  obtain ⟨tests, reserve, clear⟩ :=
    suffix.testsOfSize loaded frames env locking.1.1 (fun _ _ _ => rfl) miss
  have current := tests.afterEval (s := ⟨0, r, m⟩) (t := mid) (fun {_ _} mapped ex span =>
    (Protected.ofText num.number.write ex span (outsideText frames env ex.2)).mapped reads mapped)
    (fun safe => reads _ _ safe) reserve
  obtain ⟨z, checks, decision, text, cleanup, ⟨header, shadow, original, saved⟩, null, keep⟩ :=
    testSavedTemplates pos bound loaded frames env stack link num h suffix current clear
      byte item vec alloc pc yes (key.trans chosen) args flag stable result reads
  have trace := trace.trans checks
  have verdict : Script.scriptCheck flags coins i tx =
      (!(flags.witness && !(tx.inputWitness i).isEmpty)) := by
    rw [Spend.scriptCheck_savedEmpty flags ordered picked spent sig pkScript pos bound opcode]
    cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl
  rw [← verdict] at decision
  have one : OneItem p z.mem sp fresh buf 1 := by
    have aligned := item.2.2.1
    exact ⟨singleHeader header, item.1.1, item.1.2.1, by omega,
      original.1.1, original.1.2.2⟩
  have safe := numberOutside num (h.frame.mono h.subset) (fun _ x => .inl (.inl x)) vec
  have slot := positiveSlot h.subset env h.status item
  have align := vec.2.2.1
  obtain ⟨start, a, b, c, d, before, dest, copyData, copyHeader, data, elem, last, out,
      tail, ret, step, pc, regs, verdict, status, preserved⟩ :=
    returnBoth cleanup text.1 text.2.1 decision shadow null one item vec.1.2.1
      (by omega) saved.1.1 saved.1.2.2 alloc.1.1 vec.1.1 byte.1.1 slot safe.2.2
      (fun start prefixPath => release s t u v w start buf fresh dst ptr path run byte item
        vector vec copied alloc fills (trace.trans prefixPath))
  refine ⟨s, t, u, v, w, z, buf, fresh, dst, ptr, path, first, run, done, unlocked,
    vector, vec, copied, alloc, fills, call, trace, decision, start, a, b, c, d, before,
    dest, copyData, copyHeader, data, elem, last, out, tail, ret, step, pc, regs, verdict,
    status, ?_⟩
  intro addr len protectedRead
  rw [preserved.read protectedRead.1,
    ← keep addr len ⟨protectedRead.1.mono h.subset, protectedRead.2⟩]
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (protectedRead.2.2.2.2 absent).read_store]

end BtcLean.Impl.ISA.RV64.Verify
