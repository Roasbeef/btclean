import BtcLean.Impl.ISA.X86.EngineSuccess

/-!
  # Successful x86-64 NewEngine return for width-one scripts

  The constructor parses each of the two scripts and initializes
  the execution state. A successful constructor can still be followed
  by a rejecting Execute call, for example on OP_0.

  Checked claims:
  * The linked constructor returns from entry with an initialized
    engine and a nil error on the stated nonempty width-one domain.
  * The returned tokenizer is fresh, the input index is the one
    supplied by the caller and the stack headers are empty.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt txCopy tokenizer tokenFields)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs vm pair script len cap main alt : Word} {s : State}
  {f : Flags}
  {sig pk : List UInt8}

/-- The returned tokenizer starts on the selected script at cursor zero
with no error and opcode ordinal minus one. -/
theorem Success.fresh (h : Success p live sp fs vm pair m r script len cap main alt s) :
    Scan.Fresh s.mem (vm + 176) (if len = 0 then r 0 else script)
      (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, data.bytes.read]
  simpa only [Scan.Fresh, BitVec.add_assoc] using
    completed_fresh m vm pair script len cap r main alt

/-- The returned engine contains the original transaction input slice
pointer, input count and selected input index. -/
theorem Success.input (h : Success p live sp fs vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 72) 8 = r 6 ∧ readLE s.mem (vm + 16) 8 = readLE m (r 7 + 8) 8 ∧
    readLE s.mem (vm + 24) 8 = readLE m (r 7 + 16) 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [data.bytes.read]
  exact completed_input m vm pair script len cap r main alt

/-- The final stack headers are empty, and the engine still points to
the two script headers with the selected starting index. -/
theorem Success.headers (h : Success p live sp fs vm pair m r script len cap main alt s) :
    SliceAt s.mem (vm + 128) pair 2 2 ∧
    readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, data.bytes.read, completed,
    txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields,
    DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using stacksModel_headers vm pair len r main alt

/-- Four typed runtime responses lead to a checked final instruction
which returns the engine and nil error to the caller. -/
def Returned (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm pair main alt : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (script len cap : Word)
    (t : State) : Prop :=
  ∃ before, ViaStacks p live respond sp fs vm pair main alt r f m before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t ∧
    Success p live sp fs vm pair m r script len cap main alt t

/-- The nonempty width-one constructor path returns a nonnil engine
and a nil error for two bounded scripts with locking length other
than 23, enough stack, disabled barrier and CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and WITNESS off. The four allocation responses preserve
the live inputs and each previously allocated object. -/
theorem returns_widthOne {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 3 ≠ 0)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false) (short : r 3 ≠ 23)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (runtime : Objects p live respond sp fs r f m)
    (apart : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (first : Parsing p live m sp (r 14) e.script sig)
    (second : Parsing p live m sp (r 14) (r 0) pk)
    (size : r 3 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp fs r f m)
    (minimal : (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false)
    (witness : (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false)
    (src : Transaction p live sp (r 7)) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    ∃ vm pair main alt t, Returned p live respond sp fs vm pair main alt r f m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, main, alt, t, path, start⟩ := initStacks env e nonempty clean push short
    stack lo hi guard room runtime apart free first second size sigOk pkOk support allocations
    minimal witness
  obtain ⟨_, u, run, copy⟩ := start.initialize env
  obtain ⟨_, v, stores, done⟩ := copy.finish env src
  obtain ⟨before, out, tail, ret, last, ok⟩ := done.finish env stack canonical
  exact ⟨vm, pair, main, alt, out, before, path.append (run.trans (stores.trans tail)),
    ret, last, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
