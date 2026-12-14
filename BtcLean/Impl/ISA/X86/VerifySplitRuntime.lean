import BtcLean.Impl.ISA.X86.VerifySplitFinish

/-!
  # Runtime requests across two x86-64 interpreter calls

  The first reader and insertion leave the stack occupied. Its
  array and payload determine the second interpreter's protected
  storage. The verifier later releases the two payloads in order
  followed by the enlarged array.

  Checked claims:
  * A reached second invocation with the first push intact and
    a valid locking read reaches the locking interpreter RET with
    its final stack and the destructor service available.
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

variable {payload : List UInt8} {ret : Word}

/-- The second reader starts a new script with the first item
already on the stack. Its allocation, growth, reader cleanup and
final verifier releases are required only on the reached paths. -/
def SplitRuntime (p : Permissions) (live remaining : Word → Prop) (response : State → Option State)
    (bias move sp low fs canary data stop : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (payload : List UInt8) (token : Script.Token) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∀ fresh ptr s,
    SplitPath p live response bias move sp low fs canary r f m fresh ptr payload s →
    Eval.Payload.Split.Runtime p live response bias move sp low fs (r 9)
      (base + 523) data stop fresh [(ptr, payload)] s.regs s.flags s.mem token ∧
    ∀ array address t k,
      SplitPushed p live response bias move sp low fs (r 9) fresh ptr array address
        payload token.data s t →
      CheckedTrace p t k → k.pc = base + 750 →
      StackReleases p remaining response base sp array 2
        [(ptr, payload), (address, token.data)] k

/-- From the reached second invocation the locking interpreter
appends the second payload and the caller releases the two items
before returning the result of the locking payload. -/
theorem SplitRuntime.returned
    (runtime : SplitRuntime p live remaining response bias move sp low fs canary data stop
      r f m payload token)
    (path : SplitPath p live response bias move sp low fs canary r f m fresh ptr payload s)
    (start : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr payload
      (op :: tail) s)
    (nonempty : 0 < payload.length)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (stack : r 4 = sp + 2632) (off : r 1 = 0)
    (h : Zero p live remaining m bias sp low fs canary r)
    (scratch : Span live low 136)
    (text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode)
    (image : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size) :
    let truth := Script.castToBool token.data
    ∃ array address t u,
      SplitPushed p live response bias move sp low fs (r 9) fresh ptr array address
        payload token.data s t ∧
      CheckedTrace p t u ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, payload), (address, token.data)] u
        (Returned r remaining m sp low fs ret truth (pushStatus truth truth)) := by
  obtain ⟨insert, release⟩ := runtime fresh ptr s path
  obtain ⟨array, address, t, done⟩ :=
    start.push h.frame scratch nonempty parse pos bound insert
  obtain ⟨u, trace, ret⟩ := start.finish path done bound stack off h text image
    (fun k => release array address t k done)
  exact ⟨array, address, t, u, done, trace, ret⟩

end BtcLean.Impl.ISA.X86.Verify
