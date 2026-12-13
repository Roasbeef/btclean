import BtcLean.Impl.ISA.RV64.EngineSuccess

/-!
  # Successful RV64 NewEngine return for width-one scripts

  The constructor parses each of the two scripts and initializes
  the execution state. A successful constructor can still be followed
  by a rejecting Execute call, for example on OP_0.

  Checked claims:
  * The linked constructor returns from entry with an initialized
    engine and a nil error on the stated nonempty width-one domain.
  * The returned tokenizer is fresh, the input index is the one
    supplied by the caller and the stack headers are empty.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm pair script len cap main alt : Word} {s : State}
  {sig pk : List UInt8}

/-- The returned tokenizer starts on the selected script at cursor zero
with no error and opcode ordinal minus one. -/
theorem Success.fresh (h : Success p live sp vm pair m r script len cap main alt s) :
    Scan.Fresh s.mem (vm + 176) (if len = 0 then r 10 else script)
      (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, data.bytes.read]
  simpa only [Scan.Fresh, BitVec.add_assoc] using
    completed_fresh m vm pair script len cap r main alt

/-- The returned engine contains the original transaction input slice
pointer, input count and selected input index. -/
theorem Success.input (h : Success p live sp vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 72) 8 = r 14 ∧ readLE s.mem (vm + 16) 8 = readLE m (r 13 + 8) 8 ∧
    readLE s.mem (vm + 24) 8 = readLE m (r 13 + 16) 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [data.bytes.read]
  exact completed_input m vm pair script len cap r main alt

/-- The final stack headers are empty, and the engine still points to
the two script headers with the selected starting index. -/
theorem Success.headers (h : Success p live sp vm pair m r script len cap main alt s) :
    SliceAt s.mem (vm + 128) pair 2 2 ∧
    readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, data.bytes.read, completed,
    txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields,
    DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using stacksModel_headers vm pair len r main alt

/-- Four typed runtime responses lead to a checked final instruction
which returns the engine and nil error to the caller. -/
def Returned (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script len cap : Word)
    (t : State) : Prop :=
  ∃ before, ViaStacks p live respond sp vm pair main alt r m before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    Success p live sp vm pair m r script len cap main alt t

/-- The nonempty width-one constructor path returns a nonnil engine
and a nil error for two bounded scripts with locking length other
than 23, enough stack, disabled barrier and CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and WITNESS off. The four allocation responses preserve
the live inputs and each previously allocated object. -/
theorem returns_widthOne {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (nonempty : word sig.length ≠ 0 ∨ r 11 ≠ 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0) (short : r 11 ≠ 23)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (first : Parsing p live m sp (r 27) e.script sig)
    (second : Parsing p live m sp (r 27) (r 10) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt t, Returned p live respond sp vm pair main alt r m
      e.script (word sig.length) e.cap t := by
  obtain ⟨vm, pair, main, alt, t, path, start⟩ := initStacks env e nonempty clean push short
    stack guard room runtime apart free first second size sigOk pkOk support allocations
    minimal witness
  obtain ⟨u, run, copy⟩ := start.initialize env
  obtain ⟨v, stores, done⟩ := copy.finish env src
  obtain ⟨before, out, tail, ret, last, ok⟩ := done.finish env stack even
  exact ⟨vm, pair, main, alt, out, before, path.append (run.trans (stores.trans tail)),
    ret, last, ok⟩

end BtcLean.Impl.ISA.RV64.NewEngine
