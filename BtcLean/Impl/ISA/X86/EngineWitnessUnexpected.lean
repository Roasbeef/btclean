import BtcLean.Impl.ISA.X86.EngineParseComplete
import BtcLean.Impl.ISA.X86.BuildWitnessReturn
import BtcLean.Impl.ISA.X86.EngineWitnessReject

/-!
  # The x86-64 constructor rejects an unexpected witness

  The represented scripts both parse. The locking script matches
  neither P2SH nor a witness program. With both flags enabled the
  constructor rejects a nonempty selected witness, without examining
  its item contents or entering Execute.

  Checked claims:
  * Four typed allocation responses and the checked constructor
    reach the witness helper with the original script headers.
  * The helper checks the locking bytes, boxes error 63 via convT
    and returns through the CALL link.
  * The constructor returns the same error and a nil engine through
    its caller's saved link. No Execute result is assumed.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

/-- After four reached allocation calls the conversion contract
applies at the linked witness helper. Its incoming link and saved
RBP join the original live set for that call. -/
def WitnessRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ vm pair main alt s, ViaStacks p live respond sp fs vm pair main alt r f m s →
    s.pc = btcdAMD64BuildWitnessProgramBase → Runtime p respond (witnessLive live sp) s

/-- From constructor entry the four allocations lead to the exact
witness call. A single conversion and two checked returns lead back
to the caller with the unexpected witness error. -/
def Unexpected (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (script len cap : Word) (n : Nat) : Prop :=
  ∃ vm pair main alt s t, ViaStacks p live respond sp fs vm pair main alt r f m s ∧
    WitnessCall sp fs vm r script len cap n s ∧
    BuildWitness.ViaBuild p (witnessLive live sp) respond s t ∧
    BuildWitness.Returned p (witnessLive live sp) sp s t ∧
    Returns p t (WitnessRejected live m r sp fs)

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs : Word} {f : Flags} {sig pk : List UInt8}

/-- With P2SH and WITNESS enabled, both template tests failing and
a nonempty selected witness, the constructor rejects two bounded
complete scripts, at least one nonempty. CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and the write barrier are off. Both scripts are read
from the original input and the runtime supplies the four allocation
responses and one error conversion. -/
theorem returns_unexpected {i count n : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (fields : e.WitnessFields live n) (present : 0 < n)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (on : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = true)
    (hash : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (ordinary : Script.isPayToScriptHash pk = false)
    (absent : Script.witnessProgram? pk = none)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      ClearAt true sp vm 440 ∧ ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14))
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (helpers : WitnessImage p live m sp) (box : WitnessRuntime p live respond sp fs r f m) :
    Unexpected p live respond sp fs r f m e.script (word sig.length) e.cap n := by
  have room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
    have low := first.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
    change _ < (sp.toNat + 136) % 2 ^ 64
    omega
  obtain ⟨vm, pair, main, u, v, objects, mainCall, atAlt⟩ :=
    requestAltUnlessHash env e nonempty clean push (second.outsideHash size pkOk (.inr ordinary))
      stack lo hi first.access.guard room runtime apart free (first.step image env)
      (second.step image env) size sigOk pkOk support allocations minimal
  obtain ⟨alt, s, altCall, call, data, plain⟩ :=
    AtAlt.toBuild env e atAlt fields on hash ((allocations vm pair u objects).2 main v mainCall)
  have path : ViaStacks p live respond sp fs vm pair main alt r f m s :=
    ⟨u, v, objects, mainCall, altCall⟩
  have ready := helpers.ready env image free (apart vm pair u objects).1 second data
  obtain ⟨pc, top, _, thread, _, low, high, link, engine, _, _, _, ptr, len, _, flag⟩ := id call
  rw [← thread] at ready
  rw [ite_eq_right (Nat.ne_of_gt present)] at flag
  obtain ⟨t, run, ret⟩ := BuildWitness.returns_unexpected ready pc top link engine ptr
    (len.trans size) (by omega) absent plain flag low high (box vm pair main alt s path pc)
  exact ⟨vm, pair, main, alt, s, t, path, call, run, ret,
    call.reject data env free stack canonical ret⟩

end BtcLean.Impl.ISA.X86.NewEngine
