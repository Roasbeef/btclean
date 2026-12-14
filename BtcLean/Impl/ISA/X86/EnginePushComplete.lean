import BtcLean.Impl.ISA.X86.EnginePushSuccess

/-!
  # The full x86-64 constructor return after a P2SH match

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

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs : Word} {f : Flags} {sig pk : List UInt8}

/-- Four typed allocations lead to the checked return of a marked
engine and a nil error. The marker byte in the returned memory is one. -/
def ReturnedHash (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (script len cap : Word) (t : State) : Prop :=
  ∃ before, ViaStacks p live respond sp fs vm pair main alt r f m before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    HashSuccess p live sp fs vm pair m r script len cap main alt t ∧ readLE t.mem (vm + 82) 1 = 1

/-- With P2SH active, a complete matching script pair and a bounded
push-only unlocking script return a fresh marked engine. CLEANSTACK,
SIGPUSHONLY, MINIMALDATA, WITNESS and the write barrier are off. The
runtime provides four fresh allocations and retains the live memory. -/
theorem returns_hash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : Objects p live respond sp fs r f m)
    (engine : ∀ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
      ClearAt true sp vm 440)
    (array : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t → ClearAt true sp pair 48)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (hash : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (src : Transaction p live sp (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    ∃ vm pair main alt t, ReturnedHash p live respond sp fs vm pair main alt r f m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, u, pairPath, parsed, _⟩ := parseScriptsHash env e clean push active
    stack lo hi runtime engine array free image scanner first second size hash bound valid
  obtain ⟨main, alt, v, path, start⟩ :=
    parsed.markedStacks pairPath env support allocations minimal witness
  obtain ⟨before, t, run, ret, last, ok⟩ := start.finishHash env src stack canonical
  exact ⟨vm, pair, main, alt, t, before, path.append run, ret, last, ok, ok.marker⟩

end BtcLean.Impl.ISA.X86.NewEngine
