import BtcLean.Impl.ISA.RV64.EnginePushSuccess

/-!
  # The full RV64 constructor return after a P2SH match

  NewEngine recognizes the hash template, checks the unlocking
  script with the linked push-only scanner, sets its P2SH marker
  and parses both scripts. The subsequent stack, tokenizer and
  transaction stores retain that marker.

  Checked claims:
  * On the stated push-only, bounded and complete input domain,
    P2SH enabled and a matching locking script lead to a checked
    return with a marked nonnil engine and a nil error.
  * The two object and two stack allocations are the only external
    transitions. The constructor does not decide script validity.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp : Word} {sig pk : List UInt8}

/-- Four typed allocations lead to the checked return of a marked
engine and a nil error. The marker byte in the returned memory is one. -/
def ReturnedHash (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp vm pair main alt : Word) (r : Nat → Word) (m : Memory)
    (script len cap : Word) (t : State) : Prop :=
  ∃ before, ViaStacks p live respond sp vm pair main alt r m before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    HashSuccess p live sp vm pair m r script len cap main alt t ∧ readLE t.mem (vm + 82) 1 = 1

/-- With P2SH active, a complete matching script pair and a bounded
push-only unlocking script return a fresh marked engine. CLEANSTACK,
SIGPUSHONLY, MINIMALDATA, WITNESS and the write barrier are off. The
runtime provides four fresh allocations and retains the live memory. -/
theorem returns_hash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (stack : r 2 = sp + 200)
    (runtime : Objects p live respond sp r m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t →
      Clear sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp vm pair r m t → Clear sp pair 48)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (hash : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt t, ReturnedHash p live respond sp vm pair main alt r m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack runtime engine array free image scanner first second size hash bound valid
  obtain ⟨main, alt, v, path, start⟩ :=
    parsed.markedStacks pairPath env support allocations minimal witness
  obtain ⟨before, t, run, ret, last, ok⟩ := start.finishHash env src stack even
  exact ⟨vm, pair, main, alt, t, before, path.append run, ret, last, ok, ok.marker⟩

end BtcLean.Impl.ISA.RV64.NewEngine
