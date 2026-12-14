import BtcLean.Impl.ISA.X86.EngineParseComplete
import BtcLean.Impl.ISA.X86.EngineWitnessRun

/-!
  # The x86-64 constructor accepts an absent witness

  When both P2SH and WITNESS are enabled, a locking script outside
  both templates and an empty selected witness permit the ordinary
  constructor return. The helper does not inspect any witness item.

  Checked claims:
  * Both scripts pass the linked parser and the helper returns nil.
  * The constructor reaches tokenizer setup and retires its return
    with the ordinary engine model and a nil error.
  * Only the four original allocations require runtime responses.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded roots withObject SliceAt)
open BtcLean.Impl.ISA.X86.BuildWitness (frame)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {s t : State} {f : Flags} {respond : State → Option State}
  {sp fs vm pair script len cap main alt : Word} {sig pk : List UInt8}

private theorem allocated {g link ptr : Word} {n : Nat}
    (path : ViaStack p live respond sp g fs link n ptr s t) : Allocated p live sp ptr (24 * n) := by
  obtain ⟨_, _, _, _, _, _, _, obj, _⟩ := path
  exact obj

/-- With P2SH and WITNESS enabled, a non-hash locking script without
a witness program and an empty selected witness give a checked
constructor success. Both scripts parse within 10000 bytes each,
at least one is nonempty, and CLEANSTACK, SIGPUSHONLY, MINIMALDATA
and the write barrier are off. -/
theorem returns_witnessAbsent {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (observed : e.WitnessFields live 0)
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
    (build : Loaded live sp m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
      (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size))
    (test : Loaded live sp m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
      (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size))
    (src : Transaction p live sp (r 7)) :
    ∃ vm pair main alt t, Returned p live respond sp fs vm pair main alt r f m
      e.script (word sig.length) e.cap t := by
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
    AtAlt.toBuild env e atAlt observed on hash ((allocations vm pair u objects).2 main v mainCall)
  obtain ⟨engine, array⟩ := apart vm pair u objects
  obtain ⟨_, t, trace, start⟩ := call.resume data plain env image free engine.clear array.clear
    (allocated mainCall) (allocated altCall) second size absent build test
  have path : ViaStacks p live respond sp fs vm pair main alt r f m t :=
    ⟨u, v, objects, mainCall, altCall.append trace⟩
  obtain ⟨_, u, run, copy⟩ := start.initialize env
  obtain ⟨_, v, stores, done⟩ := copy.finish env src
  obtain ⟨before, out, tail, ret, last, ok⟩ := done.finish env stack canonical
  exact ⟨vm, pair, main, alt, out, before, path.append (run.trans (stores.trans tail)),
    ret, last, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
