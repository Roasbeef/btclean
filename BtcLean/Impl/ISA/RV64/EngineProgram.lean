import BtcLean.Impl.ISA.RV64.EngineProgramFinish
import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent

/-!
  # RV64 NewEngine accepts a native witness program

  The locking script is a witness program and the unlocking script is empty.
  P2SH and WITNESS are on. The caller passes a hash cache and a nil fetcher,
  which is all that a version 0 program needs.

  Checked claims:
  * The constructor returns an engine and a nil error, for any number of witness
    elements.
  * The engine holds the version and the program, and starts at the locking
    script.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm pair script len cap main alt : Word} {s : State}
  {pk program : List UInt8} {ver i count n : Nat}

/-- The engine that holds a witness program, before the tokenizer is set up. -/
def programStacks (vm pair len : Word) (r : Nat → Word) (main alt ver ptr n k : Word) : Memory :=
  BuildWitness.stored (stacksModel vm pair len r main alt) vm ver ptr n k

/-- The engine for a witness program with an empty unlocking script, before the
lookup of the spent output. -/
def programModel (m : Memory) (vm pair : Word) (r : Nat → Word) (main alt ver ptr n k : Word) :
    Memory :=
  storeLE 8 (txCopy m (tokenizer (programStacks vm pair 0 r main alt ver ptr n k)
    vm (r 10) (r 11) (r 12)) vm (r 13)) (vm + 72) (r 14)

/-- The model holds the program. -/
theorem programModel_program (m : Memory) (vm pair : Word) (r : Nat → Word)
    (main alt ver ptr n k : Word) :
    readLE (programModel m vm pair r main alt ver ptr n k) (vm + 392) 8 = ptr := by
  simp (disch := decide) only [programModel, txCopy, List.foldl_cons,
    List.foldl_nil, tokenizer, tokenFields, programStacks, BuildWitness.stored,
    DisjointRead.read_field, Scan.read_eight]

/-- The engine that the constructor returns when the lookup answers with the
slice `q`, `len`, `cap`. -/
def programEngineWith (m : Memory) (vm pair : Word) (r : Nat → Word)
    (main alt ver ptr n k q len cap : Word) : Memory :=
  withOutputs (programModel m vm pair r main alt ver ptr n k) vm q len cap

/-- The engine that the constructor returns without a fetcher. -/
abbrev programEngine (m : Memory) (vm pair : Word) (r : Nat → Word)
    (main alt ver ptr n k : Word) : Memory :=
  programEngineWith m vm pair r main alt ver ptr n k 0 0 0

/-- The model of the returned engine holds the program. -/
theorem programEngine_program (m : Memory) (vm pair : Word) (r : Nat → Word)
    (main alt ver ptr n k q len cap : Word) :
    readLE (programEngineWith m vm pair r main alt ver ptr n k q len cap) (vm + 384) 8 = ver ∧
    readLE (programEngineWith m vm pair r main alt ver ptr n k q len cap) (vm + 392) 8 = ptr ∧
    readLE (programEngineWith m vm pair r main alt ver ptr n k q len cap) (vm + 400) 8 = n ∧
    readLE (programEngineWith m vm pair r main alt ver ptr n k q len cap) (vm + 408) 8 = k := by
  simp (disch := decide) only [programEngineWith, withOutputs, programModel, txCopy,
    List.foldl_cons, List.foldl_nil, tokenizer, tokenFields, programStacks, BuildWitness.stored,
    DisjointRead.read_field, Scan.read_eight, and_self]

private theorem nonzero {n : Nat} (low : 0 < n) (high : n < 2 ^ 64) : word n ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt high] at this
  change n = 0 at this
  omega

/-- On a native witness program the constructor reaches the test before the
lookup. The transaction and the index are in the first two registers. -/
theorem reaches_program (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (plain : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program))
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27))
    (first : ParseInput p live m sp (r 27) e.script e.cap [])
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (p2sh : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (observed : e.WitnessFields live n) (helper : BuildWitness.NativeImage p live m sp)
    (present : r 10 ≠ 0) (src : Transaction p live sp (r 13)) :
    ∃ vm pair main alt t, ViaStacks p live respond sp vm pair main alt r m t ∧
      ReadyWith (programModel m vm pair r main alt (word ver) (r 10 + 2) (word program.length)
        (r 12 + -2)) p live sp vm pair m r e.script 0 e.cap main alt t ∧
      t.regs 10 = r 13 ∧ t.regs 11 = r 14 := by
  have fits := Program.size found
  obtain ⟨vm, pair, u, objects, atMain⟩ :=
    parseUnlessHash (sig := []) env e (.inr (by rw [size]; exact nonzero (by omega) (by omega)))
      clean push (.inr plain) stack guard room runtime apart free image first second size
      (show ([] : List UInt8).length ≤ 10000 by decide) (by omega) support minimal
  obtain ⟨clear, pairClear⟩ := apart vm pair u objects
  obtain ⟨mainCall, next⟩ := allocations vm pair u objects
  obtain ⟨main, v, firstStack, atAlt⟩ := atMain.toAlt env support mainCall
  obtain ⟨alt, s, secondStack, called, allocMain, allocAlt, frameData⟩ :=
    AtAlt.toBuildWithFrame e atAlt env witness p2sh observed (next main v firstStack)
  have path : ViaStacks p live respond sp vm pair main alt r m s :=
    ⟨u, v, objects, firstStack, secondStack⟩
  obtain ⟨entry, link, top, tls, dst, _, unlocked, _, ptr, len, cap, bit, _, _, alloc, kept⟩ :=
    called
  obtain ⟨before, ⟨pc, regs, out⟩, trace, _, last, back, rsp, g, nil, _, mid, frame, old, eq⟩ :=
    BuildWitness.returns_native (present := decide (n ≠ 0)) env image second helper free kept alloc
      clear entry top tls (by rw [link]; decide) dst unlocked ptr (len.trans size) cap present
      (by rw [bit]; simp) found
  dsimp only at back rsp g nil eq
  rw [link] at back
  subst pc
  have now := (frameData.afterWitness free clear pairClear frame old).written
    (stored_framed mid vm (word ver) (r 10 + 2) (word program.length) (r 12 + -2))
    ((frameData.afterWitness free clear pairClear frame old).bytes.stored _ _ _ _)
  rw [← eq] at now
  have loaded := (env.after now.kept).engine
  obtain ⟨t, run, dest, stack', tg, reg, same⟩ :=
    resumeWitness loaded.1 loaded.2.1 env.read env.aligned rsp nil now.vmSlot
  have start : AtTokenizerWith (programStacks vm pair 0 r main alt (word ver) (r 10 + 2)
      (word program.length) (r 12 + -2)) p live sp vm pair m r e.script 0 e.cap main alt t :=
    ⟨dest, stack', tg.trans (g.trans tls), reg, allocMain, allocAlt, by rw [same]; exact now⟩
  have through := path.append ((trace.tail last).trans run)
  have index : readLE t.mem (vm + 152) 8 = (if (0 : Word) = 0 then 1 else 0) := by
    rw [same]
    simp (disch := decide) only [now.bytes.read, BuildWitness.stored, DisjointRead.read_field]
    exact (stacksModel_headers vm pair 0 r main alt).2.1
  obtain ⟨u, init, copy⟩ := start.initialize (start.select index env) env
  obtain ⟨v, stores, ready, args⟩ := copy.finishArgs env src
  simp only at ready
  exact ⟨vm, pair, main, alt, v, through.append (init.trans stores), ready, args⟩

/-- The program pointer in the engine is not nil. -/
theorem programModel_some (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (long : 2 < pk.length) (vm pair main alt ver n k : Word) :
    readLE (programModel m vm pair r main alt ver (r 10 + 2) n k) (vm + 392) 8 ≠ 0 := by
  rw [programModel_program]
  have span := (second.access.lookup 0 (by omega)).2.2.1.1
  intro zero
  have h := congrArg BitVec.toNat zero
  rw [BitVec.toNat_add, show (2 : Word).toNat = 2 from rfl] at h
  change _ = 0 at h
  omega

/-- The frame of the lookup lies in memory that the constructor may use. -/
theorem lookup_spans (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (env : Setup p live sp m) : Span p.readable (lookup sp) 168 ∧
      Span p.writable (lookup sp) 168 ∧ sp.toNat = (child sp).toNat + 224 := by
  have layout := second.access.layout
  refine ⟨lookup_region layout.read env.read, lookup_region layout.write env.write, ?_⟩
  have := layout.read.1
  conv_lhs => rw [← child_top sp]
  rw [BitVec.toNat_add, show (224 : Word).toNat = 224 from rfl]
  omega

/-- On a native witness program the constructor returns the engine that holds
the program, and a nil error. -/
theorem returns_program (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count 0)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (plain : Script.isPayToScriptHash pk = false)
    (found : Script.witnessProgram? pk = some (ver, program))
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (runtime : Objects p live respond sp r m)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
      Clear sp vm 440 ∧ Clear sp pair 48)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27))
    (first : ParseInput p live m sp (r 27) e.script e.cap [])
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length)
    (support : StackSetup p live sp m) (allocations : StackAllocations p live respond sp r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0)
    (p2sh : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (observed : e.WitnessFields live n) (helper : BuildWitness.NativeImage p live m sp)
    (fetch : Loaded live sp m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (present : r 10 ≠ 0) (cache : r 17 ≠ 0) (fetcher : r 9 = 0)
    (src : Transaction p live sp (r 13)) (even : r 1 &&& ~~~1 = r 1) :
    ∃ vm pair main alt before t, ViaStacks p live respond sp vm pair main alt r m before ∧
      (∃ n, BtcLean.Impl.ISA.RV64.fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
      SuccessWith (programEngine m vm pair r main alt (word ver) (r 10 + 2) (word program.length)
        (r 12 + -2)) p live sp vm pair m r e.script 0 e.cap main alt t := by
  have fits := Program.size found
  obtain ⟨vm, pair, main, alt, u, path, ready, -⟩ := reaches_program env e clean push plain found
    stack guard room runtime apart free image first second size support allocations minimal witness
    p2sh observed helper present src
  obtain ⟨_, _, objects, -, -⟩ := id path
  obtain ⟨clear, pairClear⟩ := apart vm pair _ objects
  obtain ⟨read, write, low⟩ := lookup_spans second env
  obtain ⟨before, out, tail, ret, last, ok⟩ := ready.finishProgram
    (programModel_some second (by omega) _ _ _ _ _ _ _) cache fetcher env free
    clear pairClear fetch read write guard image.guard image.apart
    (by have := image.room; omega) stack even
  exact ⟨vm, pair, main, alt, before, out, path.append tail,
    ret, last, ok⟩

end BtcLean.Impl.ISA.RV64.NewEngine
