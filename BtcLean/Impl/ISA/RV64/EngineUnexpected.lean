import BtcLean.Impl.ISA.RV64.EngineWitnessSetupCall
import BtcLean.Impl.ISA.RV64.BuildWitness

/-!
  # The RV64 constructor rejects an unexpected witness

  The two selected scripts parse completely. The locking script
  matches neither a script hash nor a witness program. The constructor
  reaches the witness helper after its four allocations. One convT
  response copies the error and preserves the helper and caller links.

  Checked claims:
  * A nonempty witness on this path returns a nil engine and the
    copied error 63 before any invocation of Execute.
  * The original caller regains its stack, thread pointer and link.
    Live reads outside the constructor frame are preserved.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm pair main alt : Word}
  {sig pk : List UInt8} {i count n : Nat} {s t : State}

/-- The conversion responds only at a reached helper call. It preserves
the helper's saved link in addition to the live constructor data. -/
def WitnessRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ vm pair main alt s, ViaStacks p live respond sp vm pair main alt r m s →
    s.pc = btcdRV64BuildWitnessProgramBase →
      Runtime p respond (BuildWitness.protect live sp) s

/-- A nil engine and the copied unexpected-witness error reach the
original constructor caller. The message is identified by its header. -/
def Unexpected (live : Word → Prop) (m : Memory) (sp : Word) (r : Nat → Word)
    (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
    t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 ≠ 0 ∧
    Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
    DisjointRead sp 296 (t.regs 12) 24 ∧ Spend.ErrorAt t.mem (t.regs 12) 63 0x5aa906 40 ∧
    Preserved live sp 296 m t.mem

/-- The four allocation responses and the single error conversion
are separated by checked instructions. Both the helper and the
enclosing constructor execute their return instructions. -/
def UnexpectedRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∃ vm pair main alt s u before t,
    ViaStacks p live respond sp vm pair main alt r m s ∧
    BuildWitness.ViaBox p respond sp s u ∧ CheckedTrace p u before ∧
    (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
    BuildWitness.Rejected live m sp s t ∧ Returns p t (Unexpected live m sp r)

/-- The unexpected-witness error from the helper passes through the
linked constructor epilogue unchanged, with a nil engine. -/
theorem returnUnexpected (env : Setup p live sp m)
    (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1)
    (link : s.regs 1 = btcdRV64NewEngineBase + 1278)
    (thread : s.regs 27 = r 27) (saved : readLE s.mem sp 8 = r 1)
    (rejected : BuildWitness.Rejected live m sp s t) :
    Returns p t (Unexpected live m sp r) := by
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨back, top, tls, tab, data, table, apart, value, kept, _, liveMem⟩ := rejected
  dsimp only at back top tls tab data table apart value kept liveMem
  rw [link] at back
  subst pc
  have image := (env.after liveMem).engine
  have slot : DataAccess p.readable sp 8 :=
    ⟨env.aligned, by simpa using env.read.field 0 8 (by decide)⟩
  obtain ⟨before, out, path, ret, step, dest, rsp, g, mem, nil, iface, ptr⟩ :=
    leaveWitness image.1 image.2.1 top (kept.trans saved) even slot
      (by rw [tab]; decide)
  refine ⟨before, out, path, ret, step, ?_⟩
  unfold Unexpected
  rw [ptr, mem]
  exact ⟨dest, rsp.trans stack.symm, g.trans (tls.trans thread), nil, iface.trans tab, data,
    table, apart, value, liveMem⟩

/-- With witness verification and P2SH enabled, complete scripts outside
both templates and a nonempty witness give a checked NewEngine rejection.
CLEANSTACK, SIGPUSHONLY, MINIMALDATA and the write barrier are off. -/
theorem returns_unexpected (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (plain : Script.isPayToScriptHash pk = false) (absent : Script.witnessProgram? pk = none)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27))
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (p2sh : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (observed : e.WitnessFields live n) (pos : 0 < n)
    (helper : BuildWitness.Image p live m sp) (box : WitnessRuntime p live respond sp r m)
    (even : r 1 &&& ~~~1 = r 1) :
    UnexpectedRun p live respond sp r m := by
  obtain ⟨vm, pair, u, objects, atMain⟩ :=
    parseUnlessHash env e nonempty clean push (.inr plain) stack guard room runtime apart free image
      first second size sigOk pkOk support minimal
  have clear := (apart vm pair u objects).1
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  obtain ⟨alt, s, secondStack, called⟩ :=
    AtAlt.toBuild e atAlt env witness p2sh observed (next main v firstStack)
  have path : ViaStacks p live respond sp vm pair main alt r m s :=
    ⟨u, v, objects, firstStack, secondStack⟩
  obtain ⟨entry, link, top, tls, dst, _, _, _, ptr, len, _, bit, unset, saved, alloc, kept⟩ :=
    called
  rw [ite_eq_right (Nat.ne_of_gt pos)] at bit
  obtain ⟨after, convert, before, t, suffix, ret, step, failed⟩ :=
    BuildWitness.run env image second helper free kept alloc clear unset entry top tls
      (by rw [link]; decide) dst ptr (len.trans size) bit absent (box vm pair main alt s path entry)
  exact ⟨vm, pair, main, alt, s, after, before, t, path, convert, suffix, ret, step, failed,
    returnUnexpected env stack even link tls saved failed⟩

end BtcLean.Impl.ISA.RV64.NewEngine
