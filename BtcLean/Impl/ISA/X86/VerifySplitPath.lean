import BtcLean.Impl.ISA.X86.VerifySplitCall

/-!
  # Transport of the locking script through the first x86-64 push

  The first interpreter contains allocation and release calls. Its
  footprint preserves protected reads. Its checked steps and service
  contracts preserve each live executable image, including the
  reader needed again at the second call.

  Checked claims:
  * The locking prevector and original script bytes remain available.
  * The ordered path still has all live executable images.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

/-- VerifyScript initializes its two stacks, runs the unlocking
interpreter through RET, then enters the locking interpreter with
the copied item in its original allocation. -/
def SplitPath (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs canary : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (fresh ptr : Word) (bytes : List UInt8) (u : State) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∃ s t buf,
    CheckedTrace p ⟨base, r, f, m, fs⟩ s ∧ UnlockingCall base sp fs canary r m s ∧
    UnlockPushed p live response bias move sp low fs (r 9) buf fresh ptr bytes s t ∧
    CheckedTrace p t u ∧ SplitCall p live base sp low fs canary r m fresh ptr bytes u

variable {payload : List UInt8}

/-- The end of the path is the second interpreter call on the
occupied main stack. -/
theorem SplitPath.passed
    (h : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload u) :
    SplitCall p live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m
      fresh ptr payload u := by
  obtain ⟨_, _, _, _, _, _, _, final⟩ := h
  exact final

/-- A caller-protected executable image persists through the first
interpreter's services and both checked invocation sequences. -/
theorem SplitPath.mapped {a : Word} {code : Array (BitVec 8)}
    (h : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload u)
    (write : UserSpan p.writable (low + 16) 120)
    (mapped : Mapped a code m) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code u.mem := by
  obtain ⟨_, _, _, path, _, push, after, _⟩ := h
  exact Eval.preserve after (push.mapped write (Eval.preserve path mapped ex) ex span) ex

/-- The verifier's live reads and code images survive both the
unlocking interpreter and the checked second call. -/
def LockFrame (p : Permissions) (live : Word → Prop) (low sp err : Word)
    (m out : Memory) : Prop :=
  (∀ a k, Protected live low sp err a k → readLE out a k = readLE m a k) ∧
    ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code m →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code out

/-- The caller retains protected reads and executable images
when the first script contains a single unlocking push. -/
theorem SplitPath.frame
    (h : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload u)
    (write : UserSpan p.writable (low + 16) 120) :
    LockFrame p live low sp (r 9) m u.mem :=
  ⟨h.passed.reads, fun mapped ex span => h.mapped write mapped ex span⟩

/-- The locking object, bytes and token reader survive any
prefix preserving the caller's live reads and text. -/
theorem LockFrame.locking
    (h : LockFrame p live low sp (r 9) m u.mem)
    (pk : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (obj : Span live (r 6) 32) (objGap : DisjointRead low 136 (r 6) 32)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size) :
    Locking p u.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes := by
  have object : Protected live low sp (r 9) (r 6) 32 := ⟨obj, objGap, pk.object⟩
  have source : Protected live low sp (r 9) data bytes.length := ⟨span, gap, pk.script⟩
  have keep := h.1
  refine { pk with
    storage := ?_
    view := ⟨pk.view.span, pk.view.bound, ?_⟩
    reader := { pk.reader with code := h.2 pk.reader.code pk.reader.exec reader } }
  · have head : readLE u.mem (r 6) 8 = readLE m (r 6) 8 := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        keep _ _ (object.field 0 8 (by decide))
    unfold Storage
    erw [head, keep _ _ (object.field 28 4 (by decide))]
    exact pk.storage
  intro i hi
  have eq := keep _ _ (source.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (pk.view.contents i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The original locking script is still represented by the same
prevector, bytes and linked reader at the second call. -/
theorem SplitPath.locking
    (h : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload u)
    (write : UserSpan p.writable (low + 16) 120)
    (pk : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (obj : Span live (r 6) 32) (objGap : DisjointRead low 136 (r 6) 32)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size) :
    Locking p u.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes :=
  (h.frame write).locking pk obj objGap span gap reader

end BtcLean.Impl.ISA.X86.Verify
